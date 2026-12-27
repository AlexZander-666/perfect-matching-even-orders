# Tail41

The target is in Statement.lean. Main.lean proves Tail41.all_orders and
Tail41.all_orders_explicit. The latter expands the independent-set counts into actual finsets
on one finite simple graph with a perfect matching. No count input, enumeration oracle or
claim from the literature is assumed.

| Module | Role |
|---|---|
| Statement | Graph, order, independent point sets, exact inequality, universal quantifier |
| Bridge | One bridge between two disjoint rooted trees, coverage of edges, independent-set splitting |
| Matching | Involutive adjacent pairing, exposed roots, concrete graph and vertex count |
| Counting | Ordinary size polynomial, two root states, multiplication and reversal at a certified bound |
| Profiles | Exact reversal for two root types and the three central states, at every deficit |
| Triple | Low three coefficients and their integer arithmetic, related to the same graph |
| Period | Division by seven, one full boundary period and the first point of the next, using kernel reduction |
| Arm | Uniform inequalities for either arm, without equating their numbers of attachments |
| Center | Both central contributions, the explicit quantitative margin and coverage over p and j |
| Main | Witness as a function of m, and both final theorem statements |
| Audit | Full type and transitive axiom output for all 174 named source declarations |

## Rebuild and replay

Run from the enclosing directory. Supply an existing Lean 4.33.1 binary directory and a
built package tree matching lake-manifest.json. The tested host paths are

```sh
python3 -Bu proof/verify.py \
  --packages "$HOME/lean-workspace/jsp-lean/.lake/packages" \
  --bin "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin"
```

The verifier never runs Lake update. It copies only the declared files to a new temporary
directory inside this one, checks the nine dependency revisions and tracked files, and
compiles with one thread and warnings treated as errors. It records the full theorem types and
validates the axiom reports by comparing the exact ordered declaration names
and permitted axiom set. It replays exactly one named module at a time with leanchecker.
It then checks a stand-alone target with the original definition and requires rejection of
five altered versions. Their expected nonzero exits are reported inside the successful log.
A failed positive case, wrong rejection reason or missing audit entry fails the command.
No third-party module is rebuilt from source by this script. Its dependencies are the
specified built cache, the Lean kernel and the standard axioms propext, Classical.choice,
Quot.sound. No native_decide is used. The Lake configuration is supplied for convenience.
The validated entry point is the explicit serial verifier above.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

This version also compares both audit lists with an independent scan of the
ten source modules. The scan applies to this project's current declaration
syntax. It covers explicitly named definitions, abbreviations, structures
and theorems. It does not enumerate compiler-generated declarations or
anonymous instances. All modules, including the anonymous instance, are
replayed. The omission test removes both requests for the first declaration.
