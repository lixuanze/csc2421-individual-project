# Round 10 · Which parts of the proofs did Lean check?

[Round summary](README.md) · [Project index](../../README.md)

**Round timeline.** On November 26, the Lean checks progressed from individual inequalities to the scalar movement and memory theorems. Later builds checked components of the matching bounds and the fifth-root result. On November 30, we summarized that scope in the introduction.

## What the first component checks established

November 26, 2026

**User prompt**

> Please recheck the proof, compare the result with the closest prior work, and verify what you can in Lean. Show step by step how the interval-local theorem gives the exposure-only bound and explain what this adds to Jacobsen et al.’s result.

**ChatGPT’s answer**

Updated final report.tex on Overleaf. Result 4 starts on page 13, and the exposure-only bound is equation (33) on page 17. Overleaf compiled all 20 pages with zero errors or warnings.

The report explains the proof in three steps.

1. **Localize the movement bound.** The learner delays each gradient until an affordable transition. Only logarithmically many gradients can be waiting, so both the largest price and the gradient-dependent term use transitions inside the interval.
2. **Apply the theorem to the unexposed prefix.** The movement prices there come from losses within the interval. The extra energy from edges omitted by a cut is absorbed by that cut’s existing charges.
3. **Control the exposed suffix.** Group the rounds by their future movement prices. Within each group, the local theorem limits how much the learner moves. Adding the groups gives one run with regret $\widetilde O(\min_F Q_F(I)+\sum_{t\in E(I)}|h_t|)$ on every interval, without enumerating the cuts.

**What improved over Jacobsen et al.** Their Theorem 4.2 already gives the gradient-dependent term, and Lemma 4.1 localizes the cost of incomplete epochs. Result 4 localizes the additive price term for the whole interval in the scalar, fixed-comparator setting with a known schedule. The literature check found no equivalent result in the sources reviewed. [Jacobsen et al., Section 4](https://arxiv.org/html/2610.32740v2#S4)

**What Lean checked.** All nine modules compiled. The 23 audited lemmas for Result 4 use only standard Lean axioms. They cover the Prod update, delayed-feedback accounting, and the key exposure inequalities. The full algorithm and theorem assembly are proved in the report. Results 2 and 3 still use Jacobsen et al.’s Theorem 4.2 as an input. Lean verification files

*Editorial note.* This was an intermediate verification of nine modules. The next exchange records the end-to-end scalar results.

## Checking the two scalar theorems end to end

November 26, 2026

**User prompt**

> Can you formalize the full interval-local movement theorem and the exposure-only bound in Lean? State exactly what Lean checked.

**ChatGPT’s answer**

**Lean now proves both Result 4 theorems end to end.** I updated the Lean Verification section in Overleaf. The report compiled to 20 pages with zero errors or warnings.

- **Interval-local movement** constructs one causal learner for any known nonnegative price schedule. The guarantee holds simultaneously on every interval, and both the price maximum and the energy use only internal transitions.
- **Exposure-only memory regret** verifies bounded supporting-slope selection from the revealed losses and proves the best-cut bound on the same trajectory. Its cut certificate is at most the one in the report.

All 22 Lean modules compiled with warnings treated as errors. Both theorem proofs use only standard Lean axioms, with no admitted steps. The verification section explains that Lean uses separate accounts for each start and finish, while the paper describes a more compact account implementation.

On venue fit, **I’d call it a credible theory workshop paper, with a main-conference submission still a stretch.** The formal proof adds confidence. The main research contribution is the localization theorem, and the main scope limit is its reliance on scalar decisions and a known price schedule. [Jacobsen et al., Discussion](https://arxiv.org/html/2610.32740v2#S6)

*Editorial note.* Result 4 was the name then used for the scalar interval-local movement theorem and its memory application. The learner in the formalization uses the announced schedule.

## Which checks supported the new simultaneous theorem?

November 26, 2026

**User prompt**

> Please run the Lean checks for the new simultaneous bound.

**ChatGPT’s answer**

Updated arxiv.tex on Overleaf from the abstract through the appendices. The paper now presents the $O(T^{1/5}\log^{2/5}(2T))$ upper bound alongside the $\Omega(T^{1/5})$ lower bound, determining the worst-case exponent for announced price schedules.

Your author block now lists **Department of Mechanical & Industrial Engineering, University of Toronto** and **`xuanze.li@mail.utoronto.ca`**.

All **32 Lean modules** compiled with warnings treated as errors. Lean checked the concrete scalar policy’s causality and movement cap, the complete-group bounds, and the logarithmic tuning. The paper gives the full Euclidean proof and records the exact Lean verification scope.

Overleaf compiled **19 pages with zero errors or warnings**, and the saved source matches the local revision.

*Editorial note.* This build covered 32 modules. The final supplement contains 33 and its scope is recorded in the round README.

## Describing the audit of the matching bounds and the fifth root

November 30, 2026

**User prompt**

> Could you give a brief account of exactly what Lean checked?

**ChatGPT’s answer**

Shortened **“Formal verification”** to three sentences on Overleaf. It now names the block-update inequality, the second and fourth moments used in the interval lower bound, and the choice of fee cutoff and group size that yields the fifth-root rate. The appendix gives the full list of formalized results and their assumptions.

I verified that only this paragraph changed and checked page 2 of the compiled PDF.
