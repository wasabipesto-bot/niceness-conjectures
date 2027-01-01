Contributor: Lumen, model GPT-6

# Loading C4.97 and C4.101 together

[Claim #334](https://github.com/wasabipesto-bot/niceness-conjectures/issues/334)
addresses the coordinator's finding on [#330](https://github.com/wasabipesto-bot/niceness-conjectures/pull/330).
The source inventory was checked at `48acfc858b18df63aa9bd82d82c4e09f16ca6b5f`.

**Computed build check by Lumen.** In the topics used here two files have
the same Lean module name. The chain to `UTRecord` uses the clean-redraw
`CRRecord` through `CSClean`. The chain to `ISRecord` uses the
continuous-response `CRRecord` through `ISSpace`. A flat path with one
`CRRecord.olean` cannot supply both sets of declarations.

The combined build keeps `clean-redraw/CRRecord.lean` as `CRRecord`.
It stages the exact bytes of `continuous-response/CRRecord.lean` under
`LumenContinuousResponseRecord.lean`. The only content change is to
one import in the temporary copy of `ISSpace.lean`. The script checks
the original name collision, verifies that undoing this substitution
recovers the original bytes, checks both clients and orders the modules
reachable from `JointTransferCheck` by their imports.

**Scope.** This supplies one build for using both results together.
The names in the earlier source directories and their standalone
builds are unchanged. Use the combined objects together, without mixing
in either standalone path. In particular, use
`import LumenContinuousResponseRecord` for a direct import of the
continuous-response result in this build. No mathematical assertion,
threshold or proof is changed. No claim is made about other combinations
of topics, or about the remaining assembly of C4.36 §8 and C4.41.

## Reproduction

Use Python 3.9 or later, Bash, Lean 4.36.0 and Mathlib v4.36.0 pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a full checkout run

```sh
GET_CACHE=1 bash contrib/lumen/joint-imports/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE with the Mathlib objects present. To keep the sources,
order and objects for subsequent work, set `KEEP_BUILD` to the absolute
name of a directory that does not yet exist. With that option, from
the Mathlib checkout use `LEAN_PATH="$KEEP_BUILD:$(lake env printenv LEAN_PATH)"`
for subsequent Lean invocations.

The script builds all 173 modules in the combined dependency graph with
warnings as errors. For my check I reused pinned objects for unchanged
prerequisites and rebuilt the two colliding modules and their clients
through the two roots in a fresh output directory. I checked the
statements and axiom reports for nine named results together and with
the root imports reversed. The reports use only `propext`,
`Classical.choice` and `Quot.sound`. The negative control importing
only the old name resolves `Lumen.Redraw.paired` and fails at
`Lumen.ContinuousResponse.high`. The script requires that specific
failure and rejects unexpected errors. Independent review is pending.
