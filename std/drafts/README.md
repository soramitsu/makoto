# Standard library drafts

The [L12 sources](l12/) preserve the complete experimental standard library
from commit `920d864`. Its [status notes](l12/WAITING.md) describe the
compiler at the time of the draft. Its test package depends on syntax and
APIs that the current compiler does not support.

Kamotsu [embeds](../../crates/kamotsu/build.rs) the modules directly under
`std/`, [text](../text/src/) and [collections](../collections/src/).
The draft stays outside that inventory. In particular, its flat `string`
and `collections` modules would duplicate the names of the embedded ones.
