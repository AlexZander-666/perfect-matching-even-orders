# Failure of the last log-concavity inequality at every even order from 66

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo at luoxj@ecust.edu.cn.

For each integer m ≥ 33 we give a tree on 2m vertices with a perfect matching whose independent-set counts satisfy a(m−1)² < a(m−2)a(m). The three counts are taken on the same tree. The [paper](paper/proof.pdf) gives all seven boundary cases and a single estimate from m = 40. The historical comparison in Section 6 distinguishes the assertion for every order from the first example and the eventual bounds of [Fan](https://arxiv.org/abs/2612.23787v1) and [Fan](https://arxiv.org/abs/2610.18340v1).

## Check the result

Use Python 3 with assertions enabled and Poppler's pdftotext. These commands run from the source root.

```sh
sha256sum -c SOURCE.sha256
python3 -B count41.py
python3 -B first_check.py
python3 -B crosscheck.py
python3 -B compare.py
```

For Lean 4.33.1 use a built, clean dependency checkout matching proof/lake-manifest.json. Set PACKAGES to its absolute packages directory and LEAN_BIN to the matching toolchain's bin directory.

```sh
python3 -Bu proof/verify.py --packages "$PACKAGES" --bin "$LEAN_BIN"
```

[Statement](proof/Statement.lean) defines Tail41.Target. [Main](proof/Main.lean) proves Tail41.all_orders and Tail41.all_orders_explicit. The latter spells out the finite sets and graph assumptions. The map in [proof/README.md](proof/README.md) explains the coefficient identities, the kernel computations at small orders and the uniform bound. The historical comparison and the Python checks are independent of the formal proof. Run bash paper/make.sh in a copy to typeset the paper. The prebuilt figures also permit two pdfLaTeX passes directly on proof.tex from paper/.

## Contributions and rights

Bowen Zuo developed the approach and coordinated the work. Xiaojuan Luo supervised the research direction. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

The original Lean and script files are licensed under Apache-2.0. Copyright 2026 Bowen Zuo and Xiaojuan Luo. The manuscript, figures and accompanying prose retain their authors' rights. Dependency source trees are not bundled. Their respective licenses apply.
