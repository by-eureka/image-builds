# Eureka image builds

This private repository builds two Docker Hub distributions. The public `debganguly/lean-beam` contains upstream Beam and its Lean workspace. The private `debganguly/eureka-engine` contains the Eureka proof worker and prepared library environments. Each release qualifies Linux AMD64 and ARM64 on separate native machines. Docker Desktop selects the appropriate Linux image on Intel and Apple Silicon Macs.

## Running a proof

Choose the version that matches the project's `lean-toolchain`. This example uses a stable release with Mathlib. Put the following in `MyProof.lean`:

```lean
import Mathlib
example (n : Nat) : n + 0 = n := by simp
```

From the same directory:

```sh
image=debganguly/lean-beam:lean-4.35.0
docker pull "$image"
docker run --rm --network none \
  --mount "type=bind,src=$PWD/MyProof.lean,dst=/opt/beam-project/MyProof.lean,readonly" \
  "$image" lake env lean MyProof.lean
```

Lean exits successfully for a valid proof. For MCP clients use `docker run --rm -i` with the same mount, the command `lean-beam-mcp`, and workspace `/opt/beam-project`. A single-file mount uses the prepared dependency graph in the image. A project that declares other libraries needs its own matching Lake workspace. A nightly image provides the qualified Lean SDK and Beam. Mathlib is bundled when a matching tag exists and its toolchain agrees.

To test a published tag on a real Mac with Docker Desktop running, execute `scripts/mac-smoke.sh beam "$image"`. The check pulls using Docker's default platform, compares it with the Mac's CPU, exercises the MCP server, and tests valid and invalid proofs mounted from the host. The Python unit tests on GitHub-hosted macOS exercise the release tooling. The container integration jobs run on native Linux. To run the same pull-and-proof check on actual Macs every Tuesday, provision isolated Intel and Apple Silicon macOS runners with Docker Desktop and the extra runner label `docker-desktop`, then set `MAC_DESKTOP_TESTS=true`. The **Docker Desktop proof** workflow also accepts a specific published tag on demand.

## Release inputs

* **Beam** reads the upstream default branch, selects successful Linux toolchain jobs from the latest qualified commit on that branch, verifies the nightly selection from the corresponding qualification artifact, and pins the compiler, Beam and available Mathlib sources. Both Linux SDK archives must have an upstream SHA-256.
* **Engine** reads the checked-in environment catalog and vendored worker at the revision in `engine/SOURCE_COMMIT`. Its source is private. Updating the worker is an explicit source change. Refresh the `lean/` tree and catalog from a reviewed Engine commit and inspect upstream `docker/` changes alongside the platform adaptations here.
* Each version's build key includes the resolved inputs, SDK digests, recipe and proof checks. The dependency workspace and Beam binaries build in separate stages so a Beam-only update can reuse compiler and Mathlib layers. Published builds carry inline cache metadata, BuildKit provenance and an SBOM. The version tag and both tested platform manifests share blobs in the registry.

## CI and promotion

Push and pull-request checks exercise the release tooling on Intel and ARM Linux and macOS. First validate a full build from **Actions → Daily proof images → Run workflow**. Select `beam` or `engine`, a single version or environment, and choose `verify`. Choose `plan` for an inexpensive inventory or `publish` to register a two-platform release. The build must run the native proof interface and reject an invalid proof offline.

Publishing runs on `main` and requires the expiring Docker Hub **Read & Write** secret `DOCKERHUB_TOKEN`. A Docker personal token covers all repositories its owner can write. Rotate it in Docker and replace the GitHub secret before expiry. Each family checks Docker Hub repository visibility before its first push. Only the designated Docker Hub repositories can receive these builds.

Publication uploads candidates by digest, tests them by registry digest on each native CPU, verifies the SBOM and provenance, records each tested digest, then assembles a two-platform OCI index. Each version advances independently. A missing native proof result leaves its pull alias at the preceding release. The step summary records the source and immutable index digest. To reproduce a version across architectures, pin the top-level digest with `docker pull REPO@sha256:…`.

The scheduler resolves upstream inputs and writes a catalog summary at **09:37 UTC daily**, including before the publishing cutover. Adding `DOCKERHUB_TOKEN` starts publication on the next scheduled pass. The rollout starts with the newest stable Beam + Mathlib tag, then expands after both architectures are live. Set the repository Actions variable `DAILY_PUBLISH=false` to pause scheduled publication while keeping discovery active. The previous host publisher preserves any alias already carrying ARM64. Retire its timer once all active Beam tags pass on both architectures. It checks both families, skips already-published identical releases, and runs up to two version pairs concurrently. Use a single-version dispatch to retry a failure. TauCeti can use dedicated ephemeral native runners with more disk and memory. Assign an available runner label to `TAUCETI_AMD64_RUNNER` or `TAUCETI_ARM64_RUNNER` in the repository Actions variables. Both default to standard hosted Linux runners. The TauCeti recipe omits generated Lake setup records before copying the workspace into the runtime. In the original AMD64 image, those records occupied 17.95 GB under the project build directory. The worker loaded both Mathlib and TauCeti and passed positive and negative proof checks with those records removed.

For a rollback, pause scheduled promotion, verify that the previous immutable index has both Linux architectures, and repoint the affected alias with `docker buildx imagetools create -t REPO:ALIAS REPO@sha256:…`. Inspect the resulting index digest before resuming. Keep immutable release tags for deployed versions.

[Docker multi-platform images](https://docs.docker.com/build/building/multi-platform/) · [GitHub runner specifications](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
