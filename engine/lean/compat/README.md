# Compat variants

`lean/EurekaEngine/Compat.lean` isolates the Lean core APIs that changed across the
supported toolchains. `docker/build-env.sh` copies the right variant from this directory
over it before compiling the engine for an environment (`docker/compat-variant.py` picks it):

| Variant | Toolchains | Difference |
|---|---|---|
| `current` | Lean 4.26.0 and later | `String.Pos.Raw` positions, `resolveGlobalName` takes options, `mkErrorStringWithPos` takes a kind |
| `pre-raw-treemap` | Lean 4.24.0 … 4.25.1 | positions are `String.Pos`, older signatures of the two functions |
| `pre-raw` | Lean 4.21.0 … 4.23.0 | as above, and `Json.obj` holds an `RBNode` |

Keep `current` identical to `lean/EurekaEngine/Compat.lean`.
