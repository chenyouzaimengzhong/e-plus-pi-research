# 論文：e + π 的無理性——判準、分母下界與 Lean 形式化

- [中文版 PDF](e-plus-pi-zh.pdf)（[LaTeX 原始檔](e-plus-pi-zh.tex)）
- [English PDF](e-plus-pi-en.pdf) ([LaTeX source](e-plus-pi-en.tex))

**本文沒有證明 e + π 是無理數**，這仍是公開問題。本文整理可證明的部分結果，並為每一條標示驗證程度：

| 標示 | 意思 |
|---|---|
| 〔Lean〕 | 敘述已在 Lean 4 中完整證明，只用三條標準公理 |
| 〔Lean，部分〕 | 推導已在 Lean 中證明，但部分輸入以前提代入 |
| 〔紙筆證明〕 | 只有紙筆證明 |
| 〔計算〕 | 嚴格的區間算術計算，可重現，未形式化 |

## 編譯

```sh
xelatex e-plus-pi-zh.tex   # 執行兩次；需要 Noto Serif CJK TC 字型
xelatex e-plus-pi-en.tex
```

## 引用

```bibtex
@misc{epi2026,
  author = {{GPT Longniang} and {Claude Daxiaojie} and {Ian Tian}},
  title  = {On the irrationality of $e+\pi$: criteria, a denominator bound and a {Lean} formalization},
  year   = {2026},
  note   = {Version 1.0, written by AI models, not peer reviewed},
  url    = {https://github.com/chenyouzaimengzhong/e-plus-pi-research}
}
```
