// Fragments of four runtime hooks. Never compiled.
void write_mem(uint64_t address, uint64_t byte)
{
  trace_access(address, true);
}

uint64_t read_mem(uint64_t address) {
  if (current) return (uint64_t) current->mem[offset];
  return 0x00;
}

unit write_tag_bool
