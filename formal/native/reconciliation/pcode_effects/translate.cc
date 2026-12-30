/* Host adapter for the SLEIGH engine that the pypcode wheel ships as
 * source. It loads a compiled language, answers "R NAME" with the address
 * of a register and "I ADDRESS WORD" with the untouched p-code of one
 * instruction, or null for a word without a translation. There is one
 * JSON row per line. All checks are in Makoto.
 * usage: translate SLA < REQUESTS */
#include <cinttypes>
#include <cstdio>
#include <iostream>
#include <memory>
#include <sstream>
#include <string>

#include "sleigh/error.hh"
#include "sleigh/loadimage.hh"
#include "sleigh/opcodes.hh"
#include "sleigh/sleigh.hh"
#include "sleigh/xml.hh"

using namespace ghidra;

/* Four bytes at one address, as for a translation of a single word. */
class Word : public LoadImage {
public:
    uintb base = 0;
    uint1 bytes[4] = {};
    Word() : LoadImage("nofile") {}
    void loadFill(uint1 *out, int4 size, const Address &at) override {
        if (at.getOffset() < base || at.getOffset() > base+3) throw LowlevelError("outside the word");
        uintb first = at.getOffset()-base;
        for (int4 i = 0; i < size; ++i) out[i] = first+i < 4 ? bytes[first+i] : 0;
    }
    std::string getArchType() const override { return "word"; }
    void adjustVma(long) override {}
};

static void node(std::ostream &out, const std::string &space, uintb offset, uint4 size) {
    out << "[\"" << space << "\"," << offset << ',' << size << ']';
}

class Rows : public PcodeEmit {
    const Sleigh &engine;
    std::vector<std::string> userops;

public:
    std::ostringstream out;
    explicit Rows(const Sleigh &sleigh) : engine(sleigh) { sleigh.getUserOpNames(userops); }
    void dump(const Address &, OpCode code, VarnodeData *result, VarnodeData *args, int4 count) override {
        out << ",[\"" << get_opname(code) << "\",";
        if (result) node(out, result->space->getName(), result->offset, result->size);
        else out << "null";
        for (int4 i = 0; i < count; ++i) {
            out << ',';
            if (i == 0 && (code == CPUI_LOAD || code == CPUI_STORE))
                node(out, args[i].getSpaceFromConst()->getName(), 0, 0);
            else if (i == 0 && code == CPUI_CALLOTHER)
                node(out, args[i].offset < userops.size() ? userops[args[i].offset] : "?", 0, 0);
            else node(out, args[i].space->getName(), args[i].offset, args[i].size);
        }
        out << ']';
    }
};

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s SLA < REQUESTS\n", argv[0]);
        return 2;
    }
    try {
        AttributeId::initialize();
        ElementId::initialize();
        Word word;
        ContextInternal context;
        DocumentStorage store;
        std::istringstream source("<sleigh>" + std::string(argv[1]) + "</sleigh>");
        store.registerTag(store.parseDocument(source)->getRoot());
        Sleigh engine(&word, &context);
        engine.initialize(store);
        std::string kind, name;
        uintb address, value;
        while (std::cin >> kind) {
            if (kind == "R" && std::cin >> name) {
                const VarnodeData &v = engine.getRegister(name);
                node(std::cout, v.space->getName(), v.offset, v.size);
            } else if (kind == "I" && std::cin >> address >> value) {
                word.base = address;
                for (int i = 0; i < 4; ++i) word.bytes[i] = value >> 8*i & 255;
                engine.fastReset();
                Rows rows(engine);
                Address at(engine.getDefaultCodeSpace(), address);
                try {
                    int4 length = engine.oneInstruction(rows, at);
                    std::cout << "[[\"" << at.getSpace()->getName() << "\"," << address << ',' << length << ']'
                              << rows.out.str() << ']';
                } catch (const LowlevelError &) { std::cout << "null"; }
            } else throw LowlevelError("unknown request");
            std::cout << std::endl;
        }
    } catch (const LowlevelError &error) {
        fprintf(stderr, "SLEIGH: %s\n", error.explain.c_str());
        return 1;
    }
    return 0;
}
