# Build the worker for another Lean version

The worker uses a compatibility module for Lean APIs that changed between compiler releases. Before compiling an environment, the [image build](../../docker/build-env.sh) asks the [variant selector](../../docker/compat-variant.py) which copy of `Compat.lean` to use.

From the repository root, pass the target compiler version to the selector:

```sh
python3 docker/compat-variant.py 4.24.0
```

For this version the result is `pre-raw-treemap`. The [Dockerfile](../../docker/Dockerfile.env) copies `lean/compat/pre-raw-treemap/Compat.lean` over `lean/EurekaEngine/Compat.lean` inside the build. Run the selector for the compiler you intend to ship.

| Module | What changes |
| --- | --- |
| [current](current/Compat.lean) | Uses `String.Pos.Raw` and the newer signatures for name resolution and diagnostic messages. |
| [pre-raw-treemap](pre-raw-treemap/Compat.lean) | Uses `String.Pos` and the earlier signatures. |
| [pre-raw](pre-raw/Compat.lean) | Also handles the older `RBNode` representation of JSON objects. |

When changing the current worker's compatibility code, keep [the local build module](../EurekaEngine/Compat.lean) and the `current` image variant in sync. [Build the worker and test a tool](../../CONTRIBUTING.md#change-a-proof-tool)
