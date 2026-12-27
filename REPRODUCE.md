# 完美匹配树末端不等式复现

题面见 STATEMENT.md。数学正文见 paper/proof.pdf，式 (1) 给五处挂数，式 (2)–(3) 给缺额递推，式 (6) 给统一尾界，第 3 页为第一周期全表。形式化入口在 proof/Main.lean。由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

在解压目录用单线程复核。Python 复算只用标准库和系统 pdftotext。Lean 复核使用本机预置的只读九个依赖仓库，其他机器用对应路径。不要加 Python 的 -O 或 -I，首检程序使用断言及本目录的模块。

```sh
sha256sum -c SOURCE.sha256
python3 -B count41.py
python3 -B first_check.py
python3 -B crosscheck.py
python3 -B compare.py
python3 -Bu proof/verify.py \
  --packages "$HOME/lean-workspace/jsp-lean/.lake/packages" \
  --bin "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin"
```

first_check.log 是初次样本，耗时因环境变化。比较数学列。crosscheck.py 另从最后挂路远点重新定根，核字面子集、纸面表、Lean 首周期数值和原始计算。verify.py 会先验锁，逐个冷编译、输出类型和公理、复放，再验证语义反控。只有最后整体 PASS 才算通过。详见 proof/README.md。重排纸稿可在副本中执行 `bash paper/make.sh`，要求 pdfLaTeX、ReportLab、Liberation 与 DroidSansFallbackFull 字体。PDF 与验证依赖实际版本分开处理。
