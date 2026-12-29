# categorical-local-langlands-conjecture

just the preprint for the fargues-scholze cllc counterexample is here rn; a less general version is true, which we'll import here soon ;)

we plan to make updates to the repo; the lean file only checks computations at the moment

## Lean checks

[PGL2AtTwo.lean](PGL2_counterexample/PGL2AtTwo.lean) verifies selected algebraic steps,
including nonvanishing of the explicit cup powers in every positive degree.
The final categorical lemmas assume the Ext bounds and nonvanishing results
established in the [preprint](preprints/Fargues-Scholze%20CLLC%20preprint.pdf).
The full geometric argument remains outside Lean.

With [elan](https://github.com/leanprover/elan) installed, run these commands from the
repository root to fetch the mathlib cache and check the file with Lean 4.33.1.

```sh
lake exe cache get
lake build
```
