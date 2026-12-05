// Independently check the textual RUP subset of LRAT emitted for a Lean BV goal.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

using Integer = std::int64_t;
using Clause = std::vector<int>;

static void require(bool ok, const char *reason) {
    if (!ok) throw std::runtime_error(reason);
}

class Line {
    std::string_view rest;

public:
    explicit Line(std::string_view line) : rest(line) {}

    std::string_view next() {
        const auto start = rest.find_first_not_of(" \r\t");
        if (start == rest.npos) {
            rest = {};
            return {};
        }
        rest.remove_prefix(start);
        auto n = rest.find_first_of(" \r\t");
        if (n == rest.npos) n = rest.size();
        const auto token = rest.substr(0, n);
        rest.remove_prefix(n);
        return token;
    }

    static Integer parse(std::string_view token) {
        require(!token.empty(), "missing number");
        Integer x = 0;
        auto parsed = std::from_chars(token.data(), token.data() + token.size(), x);
        require(parsed.ec == std::errc{} && parsed.ptr == token.data() + token.size(), "invalid number");
        return x;
    }
    Integer number() { return parse(next()); }
};

class Checker {
    std::unordered_map<Integer, Clause> clauses;
    std::vector<signed char> values;
    std::vector<int> assigned;
    Integer variables = 0;
    Integer last_id = 0;
    bool empty_derived = false;

    Clause literals(Line &line, Integer first) const {
        Clause clause;
        for (Integer x = first; x; x = line.number()) {
            require(-variables <= x && x <= variables, "literal outside variable domain");
            clause.push_back(static_cast<int>(x));
        }
        std::sort(clause.begin(), clause.end());
        clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
        return clause;
    }

    // Return false when the assignment contradicts an earlier literal.
    bool assign(int literal) {
        const int var = std::abs(literal);
        const signed char value = literal > 0 ? 1 : -1;
        if (values[var]) return values[var] == value;
        values[var] = value;
        assigned.push_back(var);
        return true;
    }

public:
    void load(const char *path) {
        std::ifstream file(path);
        require(file.is_open(), "cannot open DIMACS");
        std::string row;
        Integer expected = -1;
        while (std::getline(file, row)) {
            Line line(row);
            auto first = line.next();
            if (first.empty() || first == "c") continue;
            if (expected < 0) {
                require(first == "p" && line.next() == "cnf", "invalid DIMACS header");
                variables = line.number();
                expected = line.number();
                require(0 <= variables && variables <= std::numeric_limits<int>::max() &&
                        expected >= 0 && line.next().empty(), "invalid DIMACS dimensions");
                values.resize(static_cast<size_t>(variables) + 1);
            } else {
                require(last_id < expected, "excess DIMACS clauses");
                auto clause = literals(line, Line::parse(first));
                require(line.next().empty(), "trailing DIMACS fields");
                empty_derived |= clause.empty();
                clauses.emplace(++last_id, std::move(clause));
            }
        }
        require(file.eof() && expected == last_id, "incomplete DIMACS");
    }

    void check(const char *path) {
        std::ifstream file(path);
        require(file.is_open(), "cannot open LRAT");
        std::string row;
        while (std::getline(file, row)) {
            Line line(row);
            const auto first = line.next();
            if (first.empty()) continue;
            const auto id = Line::parse(first);
            const auto op = line.next();
            if (op == "d") {
                for (Integer h; (h = line.number()) != 0;) {
                    require(h > 0, "invalid deletion");
                    clauses.erase(h);
                }
            } else {
                require(id > last_id, "non-increasing clause id");
                auto clause = literals(line, Line::parse(op));
                bool conflict = false;
                for (int literal : clause) conflict |= !assign(-literal);
                for (Integer h; (h = line.number()) != 0;) {
                    auto it = clauses.find(h);
                    require(h > 0 && it != clauses.end(), "unknown or non-RUP hint");
                    if (conflict) continue;
                    int unit = 0;
                    for (int literal : it->second) {
                        const int v = values[std::abs(literal)];
                        require(v != (literal > 0 ? 1 : -1), "satisfied clause cannot propagate");
                        if (v == 0) {
                            require(unit == 0, "non-unit hint");
                            unit = literal;
                        }
                    }
                    if (unit) assign(unit);
                    else conflict = true;
                }
                require(conflict, "claimed clause has no RUP conflict");
                for (int var : assigned) values[var] = 0;
                assigned.clear();
                empty_derived |= clause.empty();
                clauses.emplace(id, std::move(clause));
                last_id = id;
            }
            require(line.next().empty(), "trailing LRAT fields");
        }
        require(file.eof() && empty_derived, "no complete refutation");
    }
};

int main(int argc, char **argv) {
    try {
        require(argc == 3, "expected a DIMACS and LRAT path");
        Checker checker;
        checker.load(argv[1]);
        checker.check(argv[2]);
        return 0;
    } catch (const std::exception &err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
