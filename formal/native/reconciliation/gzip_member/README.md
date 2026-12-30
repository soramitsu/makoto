# One gzip member

`gzip_member FILE LIMIT OUTPUT` restores a file that holds exactly one gzip
member. It refuses a member whose content is larger than the limit, a cut or
changed file and any bytes after the member. The packed file may have up to
96 MiB. The decoder is [flate2](../../../../libraries/flate2). The proof
archives keep their LLVM listings in this form, and the drivers compare the
restored text with a digest. The reader replaces the function `restore` in
[semantics_ir.py](../semantics_ir.py).

The package has a path to the library, so a copy needs the same depth below
the checkout. [semantics_host.sh](../semantics_host.sh) and the test make
such a copy.

```sh
sh formal/native/reconciliation/gzip_member/test.sh
```
