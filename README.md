# Eureka proof images

Choose **Lean Beam** to compile a Lean file or inspect goals over MCP. Choose **Eureka Engine** to send structured requests to a proof worker with a particular compiler and library.

| Image | Pull access | Choose a version |
| --- | --- | --- |
| `debganguly/lean-beam` | Public | Match your project's `lean-toolchain` to a [published Beam tag](https://hub.docker.com/r/debganguly/lean-beam/tags). Stable Mathlib images include a prepared Lake project. |
| `debganguly/eureka-engine` | Docker Hub account with pull access | Match the compiler **and** library using the [Engine environment directory](https://by-eureka.org/app/environments). [Run an Engine worker](docs/use-images.md#send-a-request-to-an-engine-worker) |

## Running a proof

You need Docker running on Linux or Docker Desktop, and a shell in a directory where you can save a file. Create `MyProof.lean`:

```lean
import Mathlib
example (n : Nat) : n + 0 = n := by simp
```

This example uses a published AMD64 image. On Apple Silicon, this command uses Docker Desktop's AMD64 emulation. For native execution, select a tag that lists `linux/arm64` and set `platform=linux/arm64`.

```sh
image=debganguly/lean-beam:lean-4.35.0
platform=linux/amd64
docker pull --platform "$platform" "$image"
docker run --rm --network none --platform "$platform" \
  --mount "type=bind,src=$PWD/MyProof.lean,dst=/opt/beam-project/MyProof.lean,readonly" \
  "$image" lake env lean MyProof.lean
```

A valid proof exits with status zero. Replace the example with `example : 1 + 1 = 3 := by decide` and repeat the run. Lean reports the failing line and returns a nonzero status. [Choose a platform, pin a digest or use MCP](docs/use-images.md)

## Release inputs

Beam versions follow qualified upstream compiler builds. Engine versions come from a reviewed worker revision and environment catalog. [How inputs and build keys are selected](docs/releases.md#release-inputs)

## CI and promotion

Start with a read-only plan for one version. The release guide covers native verification, publication gates, scheduling, retries and rollback. [Plan a release](docs/releases.md#plan-one-version) · [Contribute a change](CONTRIBUTING.md)

For help with a published image, include the repository, tag or digest, platform and failing command. [Contact Eureka](https://by-eureka.org/#contact-title)
