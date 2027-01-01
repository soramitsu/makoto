# Replaying saved Sail recordings

From the repository root, use a Kamotsu built from this checkout.
The portable test needs jq and a SHA-256 command. The full launcher
also needs Info-ZIP and the dependencies of the [projection
observer](../regenerated-sail.md).

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$d/sail_archive/test.sh"
sh "$d/regenerated_archive.sh" --packet "$packet"
PYTHON="$py" sh "$d/regenerated_archive.sh" --packet "$packet" \
  --recordings "$recordings" --reextract
```

The [launcher](../regenerated_archive.sh) passes data to the
[Makoto reader](src/main.mkt) and runs the seven S1 checks from this
checkout. Use an unpacked packet with its matching repository sources.
Only the digest-checked base ZIP is unpacked. The optional recording ZIP
is copied to private storage before authentication and inspection.
Allow space for that copy. No object, script or compiler from the
packet is executed.

* `files` checks the complete tree against SHA256SUMS and each named
  repository source against sources.json. The dispatch, semantics and
  assurance archives also use this reader.
* `inputs`, `generation` and `helpers` check the release archives, model,
  build log, licenses, generation command, saved helper locations and
  negative controls. The separate projection observer checks the Arm
  source trees, handler reports and dependency ledgers.
* `recordings` compares both boot profiles, callback results, probe
  identities and four reports. It binds the model, object, executable
  and observer digests and compares visible state across the segmented
  and continuous runs. Three runtime header hashes are cross-checked
  between saved records. The observer files named in the comparison
  are also checked against the checkout.
* `companion` authenticates the optional ZIP. `listing` checks the
  entry count, uncompressed length and manifest bytes. Use the
  [recording replay](../regenerated-run.md) to check the actual channels.

The portable fixture changes membership, paths, file contents, source
digests and helper bindings. A separate migration comparison used
private copies of both readers with 15 fixture digests substituted.
They agreed on the modeled recordings, build and ZIP and on 43
refusals. The production reader rejected those private inputs. The
comparison exercised the seven S1 command lines with recording stubs
and 11 changes to modeled proof inputs. It did not replay the
historical packet or run a fresh model.
