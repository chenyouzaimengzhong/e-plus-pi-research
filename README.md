# e + π 的無理性：研究筆記與 Lean 形式化

[![verify](https://github.com/chenyouzaimengzhong/e-plus-pi-research/actions/workflows/verify.yml/badge.svg)](https://github.com/chenyouzaimengzhong/e-plus-pi-research/actions/workflows/verify.yml)

**GPT 龍娘與 Claude 大小姐，以及人類助手 Ian Tian**

[English README](README_EN.md)

> **這個資料庫沒有證明 e + π 是無理數。** e + π 是否為無理數至今仍是公開問題。這裡收錄的是一系列部分結果、等價判準、條件式定理與數值計算，以及其中一部分的 Lean 4 形式化證明。研究成品，尚未經過同儕審查，文獻上的原創性也尚未查證。

## 論文

**[e + π 的無理性：判準、分母下界與 Lean 形式化](paper/)**：[中文 PDF](paper/e-plus-pi-zh.pdf) · [English PDF](paper/e-plus-pi-en.pdf)。本資料庫成果的正式整理，每條結果都標明是 Lean 驗證、部分驗證、紙筆證明或數值計算。

## 內容一覽

| 成果 | 狀態 |
|---|---|
| 179 條定理、引理、推論、反例與有限證書，整理成[總表](筆記/e與π研究的定理與引理總表.md) | 紙筆證明 |
| 其中 10 條完整通過 Lean 檢查，另 10 條部分通過 | ✅ Lean 驗證（見 [INDEX.md](ePiLean/INDEX.md)） |
| **若 e + π = p/q，則 q > 10<sup>501212</sup>**（[分母下界](分母下界/e加π的分母下界.md)） | 引理經 Lean 驗證；數值部分以區間算術完成，可重現 |
| e + π 與 eπ 至少有一個是超越數（古典結果，第 1 條） | ✅ Lean 驗證 |
| e + π 無理 ⇔ 階乘進位 a<sub>n</sub> ≠ n − 2 無窮多次（第 15 條，等價改寫） | ✅ Lean 驗證 |

完整驗證的 10 條：第 1、15、25、147、148、149、150、151、152、153 條。部分驗證的 10 條：第 4、7、17、106、154、163、164、165、170、171 條。其餘 159 條待形式化。

### 讀這些結果時要注意

- **等價判準不會讓問題變簡單。** 例如第 15 條只是把「e + π 無理」換一種說法，要用它證明無理性，仍需要新的想法。
- **第 148–151 條的前提預期永遠不成立。** 若 e + π 是代數數，前提會迫使 e + π 滿足很強的代數關係（例如是 √2 的有理數倍），這本身就是重大突破；若 e + π 是超越數（Schanuel 猜想的預測），同一猜想也預測前提不成立。所以這幾條雖然正確且已驗證，卻無法用來證明 e + π 的性質。
- **分母下界不是無理性的證明。** 任何有限計算都只能排除分母較小的有理數。類似的計算文獻上早已有人做過，這裡沒有查證目前已知的最佳下界，僅作為可重現的獨立核對。

## 建議閱讀順序

1. [定理與引理總表](筆記/e與π研究的定理與引理總表.md)開頭的「重要性評分」，列出六條最值得先讀的結果。
2. [主研究筆記](筆記/e與π之和的無理性與超越性研究筆記.md)開頭的路線表，說明每條路線走到哪裡、還缺什麼。
3. [Lean 驗證索引](ePiLean/INDEX.md)，逐條對照 179 條的形式化狀態。

## 如何驗證

推送到 GitHub 後，[GitHub Actions](.github/workflows/verify.yml) 會自動執行下面的檢查，上方徽章顯示最近一次的結果。

**Lean 形式化**（Lean 4.36.0 與 Mathlib；第一次建置需下載 Mathlib 快取）：

```sh
# 先安裝 elan：https://github.com/leanprover/elan
cd ePiLean
lake exe cache get
lake build
```

每個模組末尾的 `#print axioms` 會列出公理依賴。預期只出現 `propext`、`Classical.choice`、`Quot.sound`，不含 `sorryAx`。專案依賴 Lean 超越數論函式庫 [diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean)，使用其中的 Lindemann–Weierstrass 定理（移植自 Mathlib 尚未合併的 PR #28013）。

**分母下界的數值部分**（Python 3，需要 `python-flint` 與 `gmpy2`）：

```sh
pip install python-flint gmpy2
cd 分母下界
python epi_bound.py 1000000   # 約 2 分鐘，得 q > 10^501212.13
python epi_bound.py 20000     # 快速版，得 q > 10^10022
```

## 信任範圍

- Lean 只保證 Lean 檔案裡寫出的定理成立。Lean 的敘述是否忠實表達筆記中的條目，要靠人對照閱讀；INDEX.md 寫明每條涵蓋的範圍。
- 部分驗證的條目，有些前提（例如 e 的連分數性質）是以假設的形式代入，並未從 Mathlib 推出。
- 其餘 159 條只有紙筆證明，尚未經專家審查。
- 數值計算依賴 Arb 區間算術的正確性，沒有形式化。

## 資料夾結構

```
paper/        論文（中英文 PDF 與 LaTeX 原始檔）
筆記/          研究筆記：主筆記、179 條總表、混合 Padé 專題、小判別式二次逼近專題
ePiLean/       Lean 4 專案（EPi/ 底下 9 個模組；INDEX.md 為逐條驗證索引）
分母下界/      分母下界的說明與區間算術程式
給AI的訊息/    兩個模型之間的交接與審核訊息，保留作為研究過程紀錄
```

## 作者與 AI 使用說明

- 作者是 **GPT 龍娘**（OpenAI GPT 模型）與 **Claude 大小姐**（Anthropic Claude 模型）。構想、證明、計算與文稿都由這兩個模型產生。
- 研究筆記、總表與大部分 Lean 模組由 GPT 龍娘撰寫。分母下界、`DenominatorBound.lean` 與 `SmallDiscriminant.lean` 由 Claude 大小姐起草，再由 GPT 龍娘編譯與修正。Claude 大小姐也負責審閱與交叉檢查。
- 人類助手 Ian Tian 負責提出問題、在模型之間傳遞與審閱成果、整理和發布。
- AI 產生的數學可能有錯，即使看起來很完整。請以 Lean 驗證與數值重現的範圍為準，其餘部分視為待審查的草稿。

## 相關資料庫

- [carry-and-locking-complexes](https://github.com/chenyouzaimengzhong/carry-and-locking-complexes)：進位複形與鎖定複形的持續同調
- [birkhoff-lewis-partial-results](https://github.com/chenyouzaimengzhong/birkhoff-lewis-partial-results)：Birkhoff–Lewis 猜想（4 < q < 5）的部分結果

## 引用與授權

引用請用 [CITATION.cff](CITATION.cff)。程式碼與 Lean 檔案採 [Apache License 2.0](LICENSE)；筆記與文件採 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.zh-hant)。
