# Verify and release proof images

## Plan one version

Open **Actions → Daily proof images → Run workflow** on `main`. Select a family (`beam` or `engine`), set **selection** to one tag or environment ID, and choose **plan**. The job summary lists the family, version, source and build key. Planning resolves release inputs without building an image. [Daily proof images workflow](../.github/workflows/images.yml)

| Operation | What to expect |
| --- | --- |
| `plan` | A catalog summary. Use it to confirm the source and selected version. |
| `verify` | Builds on native Linux AMD64 and ARM64 runners, checks the native image and exercises its proof interface offline. |
| `publish` | Stages each native build by digest, checks it and promotes the tested pair. Requires the publishing credential. Already released, identical pairs can be skipped. |

## Release inputs

**Lean Beam** uses the latest qualifying commit on the upstream default branch. The planner checks the Linux toolchain jobs and verifies the nightly from the qualification artifact. It pins Beam, the Lean SDK and compatible Mathlib where available. Each SDK archive needs an upstream SHA-256. [Upstream resolution](../beam/upstream.py)

**Eureka Engine** uses the [environment catalog](../engine/environments.json) and the vendored worker revision in [SOURCE_COMMIT](../engine/SOURCE_COMMIT). To update the worker, copy the reviewed Engine commit’s `lean/`, `gateway/tools.json`, `tests/contracts/invalid-tool-inputs.json` and the five Lean environment examples in `docs/examples/` under `engine/` and record the commit in `SOURCE_COMMIT`. The two JSON files supply the native dispatch tests. CI and native Engine builds check each Git object against that revision before qualification. Update environment dependency pins when qualifying a new project revision. Compare upstream Docker changes with the platform adaptations in [engine/docker](../engine/docker). To see which compatibility module the build will use, run `python3 engine/docker/compat-variant.py 4.24.0` with the target compiler version. This example selects `pre-raw-treemap`. TauCeti omits generated Lake setup records from the runtime layer. Its proof check still loads the project libraries.

The offline Engine check erases a proof without changing its declared type and checks that a data-valued local binding stays in the returned source. It also checks that erasing local bindings in a mutual proof preserves their distinct inferred types with cached and explicit imports. Aeneas, Cslib, Physlib, PrimeGapsLib and TauCeti verify the [examples from their Engine guides](../engine/docs/examples) with both import modes. Both modes must accept the completed proof and reject the same statement with a placeholder.

The Engine recipe checks the Mathlib toolchain before fetching its compiled artifacts. If both Lake cache commands fail, the recipe retries the download once in the same build so it can reuse files from the first attempt.

For either family, the [planner](../scripts/plan.py) combines the inputs, SDK digests, recipe and proof checks into a build key. Changes to a release gate therefore requalify the affected images. The build stages let Beam updates reuse compiler and dependency layers.

## Publish a verified pair

1. Use **verify** for the selected version. Both native jobs check valid and invalid proofs. For Engine, the worker must reject fractional verbosity, report an explicit-import timeout, and then answer the proof requests on the same connection. It must return the checked source with the bundled imports and identify the declarations that failed verification.
2. For publication, the repository's `DOCKERHUB_TOKEN` secret must grant the publisher read/write access to the intended Docker Hub repository. Rotate expiring credentials in Docker Hub and update the secret. Before pushing, the release code checks the destination and visibility: public for Beam, private for Engine.
3. Run **publish** for the same selection. Each platform candidate is uploaded by digest with provenance and an SBOM, pulled back and proof-tested. Each native job returns its tested index digest. Promotion reads those two digests, checks their architectures and attached manifest descriptors, assembles the release index and points the version alias to it. The summary records the source and index digest. Save this digest for deployments and rollback. [Native build and promotion](../.github/workflows/version.yml)

Each version advances independently. If a platform fails, inspect that job and dispatch the single version again after the failure is resolved. On a retry, each available native image is pulled by its saved digest. The job checks its platform, SBOM and provenance, repeats the proof check and confirms the staging tag still resolves to that digest. The previous alias remains usable until promotion. For a space-constrained TauCeti build, set `TAUCETI_AMD64_RUNNER` or `TAUCETI_ARM64_RUNNER` to the appropriate available runner label.

## Schedule and pause publication

At 09:37 UTC daily the scheduler resolves the catalog. A configured token enables scheduled publication unless `DAILY_PUBLISH=false`. Without publication the scheduled run stops after discovery. During the initial cutover the newest stable Beam + Mathlib version goes first. Once both architectures are present, the next pass can advance the remaining catalog, at most two version pairs at a time. Retire any legacy host publisher only after confirming the active Beam tags contain both native platforms. [Pending release selection](../scripts/pending.py)

The Docker Desktop proof is a separate check. To enable it, provide isolated Intel and Apple Silicon macOS runners labeled `docker-desktop` and set `MAC_DESKTOP_TESTS=true`. It runs on Tuesdays or by manual dispatch for a public Beam tag. Hosted macOS PR checks run tooling tests. [Docker Desktop proof](../.github/workflows/mac-desktop.yml)

## Roll back a version alias

1. Set `DAILY_PUBLISH=false` and let any in-progress publication finish. Record the current alias digest and retrieve the previous qualified **index digest** from its successful release summary.
2. Inspect the previous reference with `docker buildx imagetools inspect REPO@sha256:…`. Confirm the expected Linux AMD64 and ARM64 manifests.
3. With the publishing account, substitute the actual repository, alias and complete digest in `docker buildx imagetools create -t REPO:ALIAS REPO@sha256:…`. Inspect `REPO:ALIAS` again and compare the resulting digest with the saved index.
4. Resolve the cause of the bad release before resuming scheduled publication. Deployments pinned by digest keep their selected content. Keep the immutable build tags for deployed versions.
