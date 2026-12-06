# Engine compiler compatibility

The [version selector](../../docker/compat-variant.py) chooses the module that the [image build](../../docker/Dockerfile.env) compiles as `EurekaEngine/Compat.lean`. From the engine directory, run `python3 docker/compat-variant.py 4.24.0` to check a toolchain. This example selects `pre-raw-treemap`.

| Lean version | Module | Lean API |
| --- | --- | --- |
| 4.21–4.22 | [pre-raw](pre-raw/Compat.lean) | `String.Pos` positions and `RBNode` JSON objects |
| 4.23–4.24 | [pre-raw-treemap](pre-raw-treemap/Compat.lean) | `String.Pos` positions and tree-map JSON objects |
| 4.25 onward | [current](current/Compat.lean) | `String.Pos.Raw` positions and newer diagnostic and name-resolution signatures |
