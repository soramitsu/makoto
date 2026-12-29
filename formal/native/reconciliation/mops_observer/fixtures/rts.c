/* The observer must retain each body and the intervening comment. */
void write_mem(uint64_t address, uint64_t byte) {
    bytes[address] = byte;
}
uint64_t read_mem(uint64_t address) { return bytes[address]; }
/* tag access */
unit write_tag_bool(const uint64_t address, const bool tag) {
    tags[address] = tag;
    return UNIT;
}
bool read_tag_bool(const uint64_t address) { return tags[address]; }
