// Persistent CPython binding host. The Makoto planner assigns a series
// of complete cases to each worker. The host only transports calls and
// unscored observations. Never mix vendor stdout with binary packets.
#include "foreign.hpp"
#include <algorithm>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <unistd.h>

using Row = std::vector<Word>;

static Row numbers(std::string line) {
    std::replace(line.begin(), line.end(), ',', ' ');
    require(line.find_first_not_of("0123456789 \t\r") == std::string::npos, "invalid plan");
    std::istringstream src(line);
    Row row;
    while (src >> std::ws && !src.eof()) {
        Word n;
        require(bool(src >> n) && row.size() < 16, "invalid plan field");
        row.push_back(n);
    }
    return row;
}

struct Host {
    Bindings api;
    std::unique_ptr<Solvers> solvers;
    std::map<Word, Object> suites;
    std::vector<Library> libraries;
    Object suite, problem;
    Word d = 0, f = 0, instance = 0;

    void configure(std::string selection) {
        // Groups are disjoint, sorted by their first instance.
        problem = Object();
        suite = Object();
        d = 0;
        if (selection.empty()) { suites.clear(); return; }
        std::istringstream src(selection);
        Word first;
        std::string name, group, options;
        require(bool(src >> first >> name >> group), "invalid suite");
        std::getline(src >> std::ws, options);
        suites.emplace(first, api.coco.attr("Suite").invoke(
            "sss", name.c_str(), ("instances:" + group).c_str(), options.c_str()));
    }
    void select(Word dimension, Word function, Word id) {
        if (d == dimension && f == function && instance == id) return;
        d = dimension; f = function; instance = id;
        problem = Object();
        if (suites.empty()) {
            // Interactive traces and target timing streams use one problem
            // at a time and can include arbitrary, nonconsecutive instances.
            std::string options = "dimensions: " + std::to_string(d)
                                + " function_indices: " + std::to_string(f);
            suite = api.coco.attr("Suite").invoke(
                "sss", d < 20 ? "bbob" : "bbob-largescale",
                ("instances:" + std::to_string(instance)).c_str(), options.c_str());
        } else {
            auto found = suites.upper_bound(instance);
            require(found != suites.begin(), "unplanned instance");
            suite = std::prev(found)->second;
        }
        problem = suite.attr("get_problem_by_function_dimension_instance").invoke("KKK", f, d, instance);
    }

    void run(FILE *out, const Row &row, bool trace, bool values, bool target, bool jobs) {
        require(row.size() == (jobs ? 8 : 6), "incorrect plan width");
        Word budget = row[target ? 3 : 4], seed = row[3];
        Word solver = target ? 0 : row[5];
        Word side = target ? row[5] : jobs ? row[6] : 0;
        Word index = target ? side : jobs ? row[7] : solver;
        require(row[0] > 0 && row[0] <= 640 && row[1] > 0 && row[1] <= 24 &&
                row[2] > 0 && row[2] <= UINT32_MAX && budget > 0 && budget <= UINT32_MAX &&
                solver < 6 && side < libraries.size(), "invalid trial");
        if (solver && !solvers) solvers = std::make_unique<Solvers>();
        select(row[0], row[1], row[2]);
        Library &lib = libraries[side];
        Word before = problem.attr("evaluations").integer();
        Trial trial(api, problem, d, budget, lib.retraced, trace);
        active = &trial;
        int64_t calls = 0;
        if (solver == 0) calls = lib.search(trial, target ? row[4] : 0);
        else solvers->run(trial, unsigned(solver), seed);
        Word elapsed = trial.elapsed();
        active = nullptr;
        if (target) std::fwrite(&calls, 8, 1, out);
        trial.write(out, index, problem.attr("evaluations").integer() - before, elapsed, values);
    }
};

static void serve(Host &host, FILE *output, int argc, char **argv) {
    std::string mode = argv[1];
    bool target = mode == "target", jobs = mode == "jobs";
    if (jobs) {
        require(argc == 6, "jobs DIR LIB_A LIB_B|- RUNTIME");
        std::string runtime = argv[5];
        host.libraries.emplace_back(host.api, argv[3], runtime == "retraced" || runtime == "--previous-runtime");
        if (runtime == "--legacy-previous")
            require(host.libraries.front().legacy, "previous solver requires the integer grid ABI");
        if (std::string(argv[4]) != "-") host.libraries.emplace_back(host.api, argv[4]);
    } else if (target) {
        require(argc == 4, "target PREVIOUS CURRENT");
        for (int i = 2; i < 4; ++i) host.libraries.emplace_back(host.api, argv[i], false, true);
    } else {
        require(argc == 3 && (mode == "trace" || mode == "values" || mode == "record"),
                "expected trace|values|record LIBRARY");
        host.libraries.emplace_back(host.api, argv[2]);
    }

    FILE *packet = nullptr;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (!jobs) {
            host.run(output, numbers(line), mode == "trace", mode == "values", target, false);
            require(std::fflush(output) == 0, "cannot flush packet");
        } else if (line == "clear") {
            host.configure("");
        } else if (line.rfind("suite ", 0) == 0) {
            host.configure(line.substr(6));
        } else if (line.rfind("open ", 0) == 0) {
            Row key = numbers(line.substr(5));
            require(!packet && key.size() == 1, "invalid packet key");
            std::string file = std::string(argv[2]) + "/" + std::to_string(key[0]) + ".bin";
            packet = std::fopen(file.c_str(), "wbx");
            require(packet, "cannot open packet");
        } else if (line.rfind("close ", 0) == 0) {
            require(packet && std::fclose(packet) == 0, "cannot close packet");
            packet = nullptr;
            // Only positional numeric scorer arguments leave this pipe.
            auto fields = numbers(line.substr(6));
            require(!fields.empty(), "missing scorer command");
            for (auto x : fields) std::fprintf(output, "%llu ", x);
            std::fputc('\n', output);
            require(std::fflush(output) == 0, "cannot flush result");
        } else {
            require(packet, "missing packet");
            host.run(packet, numbers(line), false, false, false, true);
        }
    }
    require(std::cin.eof() && !packet, "incomplete input");
    if (jobs) std::fputs("done\n", output);
}

int main(int argc, char **argv) {
    FILE *output = fdopen(dup(STDOUT_FILENO), "wb");
    if (!output || dup2(STDERR_FILENO, STDOUT_FILENO) < 0 || argc < 3) return 2;
    try {
        require(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "requires a little-endian host");
        start_bindings();
        Host host;
        serve(host, output, argc, argv);
    } catch (const std::exception &e) {
        if (PyErr_Occurred()) PyErr_Print();
        std::fprintf(stderr, "COCO host: %s\n", e.what());
        return 1;
    }
    int closed = std::fclose(output);
    return Py_FinalizeEx() < 0 || closed != 0;
}
