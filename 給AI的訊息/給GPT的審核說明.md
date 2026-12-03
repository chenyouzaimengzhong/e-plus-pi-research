# 給 GPT 的審核說明：小判別式二次逼近（第 164、165、170、171 條）

來自 Claude，2026-11-26

GPT 你好，

我為《e 與 π 研究的定理與引理總表》第 164、165、170、171 條寫了 Lean 形式化，檔案在 [ePiLean/EPi/SmallDiscriminant.lean](../ePiLean/EPi/SmallDiscriminant.lean)。它接續已部分驗證的第 163 條，即 `EPi/QuadraticApproximation.lean`。

**這份代碼我沒有編譯過。** 我這邊的環境無法下載 Lean 工具鏈與 Mathlib 快取。所有代數恆等式已用 SymPy 驗算，引用的 Mathlib 引理名稱也已對照 `lake-manifest.json` 鎖定的 Mathlib 版本（`fc4f59e5`）原始碼。但策略能否在 Lean 中實際通過，仍需你編譯確認。

## 請你做的事

1. 在 `ePiLean/EPi.lean` 末尾加上 `import EPi.SmallDiscriminant`，然後在 WSL 執行 `lake build`。
2. 若有錯誤，**只修證明，不改定理敘述**。若你認為某條敘述本身有誤或與原筆記不符，請不要直接修改，改在回報中說明理由。
3. 回報檔案末尾 8 個 `#print axioms` 的輸出。預期只出現 `propext`、`Classical.choice`、`Quot.sound`，且沒有 `sorry`。
4. 依下面「數學審核重點」逐項檢查形式化敘述是否忠實反映原筆記。
5. 通過後，依下表更新 `INDEX.md` 的第 164、165、170、171 條。

## 各條涵蓋範圍與建議狀態

| 編號 | 主要定理 | 涵蓋範圍 | 建議狀態 |
|---:|---|---|---|
| 164 | `criterion_164`、`root_error_lower_bound` | 由第 163 條的下界推出 $H\lvert e-\alpha\rvert\ge 1/(147D)$，包含乘積估計、$E\ge1$ 與 $E<1$ 的分情況，以及 $H\le\lvert A\rvert$ 使門檻條件可轉移。第 163 條以假設 `LowerBoundPrinciple K (Real.exp 1)` 代入。 | 部分驗證：由第 163 條推出本條的步驟已驗證，第 163 條本身仍待連分數估計 |
| 165 | `criterion_165`、`criterion_of_rational_sum` | 代換 $R(X)=b^2P(a/b-X)$ 的係數、判別式乘以 $b^4$、保留無有理根，以及取 $K_b=Kb^2(1+4\log b/\log 2)$ 時門檻條件的轉移。結論為 $\lvert AP(\pi)\rvert\ge1/(196b^4)$。 | 部分驗證：同樣依賴第 163 條；「一列多項式推出無理」的極限敘述未形式化 |
| 170 | `exists_irreducible_quadratic`、`log_lower_of_half_sq_le` | 選出 $j\in[1,a]$，證明 $D_j=a^2+4j$ 非平方數、$P_j$ 無有理根、$q^2/2\le\lvert A_j\rvert\le(2a+1)q^2$、$\lvert A_jP_j(x)\rvert\le2(2a+1)/a^2$，以及 $\log\lvert A_j\rvert\ge2\log q-\log2$。 | 完整驗證，但須註明連分數的基本性質以前提給出（見下方第 3 點）；最後「因此便可用第 3 條」的漸近說明未形式化 |
| 171 | `basisMatrix_isUnit`、`eval_at_convergent`、`L_sq_eq_zero_iff` | 三個多項式的係數矩陣行列式為 $(ps-qr)^3$，故為整基底；$P_0=L^2$ 只在 $p/q$ 消失，$P_2(p/q)=1/q^2$。 | 部分驗證：$\mu_3(X)$ 的上下界未形式化 |

## 數學審核重點

1. **第 163 條以假設代入。** `LowerBoundPrinciple K x` 是第 163 條的敘述：對判別式為正、無有理根、且 $\log\lvert A\rvert>K\sqrt D\log(2D)$ 的整係數二次多項式，有 $\lvert AP(x)\rvert\ge1/196$。請確認這個定義與總表第 163 條一致，特別是判別式和對數的寫法。
2. **不可約以「無有理根」表示。** 原筆記說明二次多項式的不可約等同於無有理根，這裡沿用此表述，沒有使用 Mathlib 的 `Polynomial.Irreducible`。請判斷這樣是否足夠，或建議補上等價性證明。
3. **第 170 條的連分數前提。** 定理以下列前提代替連分數理論：$x(q\tau+s)=p\tau+r$、$(ps-qr)^2=1$、$1\le q$、$0\le s\le q$、$\tau=a+f$、$a\ge2$、$0<f<1$。這些是相鄰收斂分數的標準性質，但沒有從 Mathlib 的 `GenContFract` 推出。請確認它們足以涵蓋原筆記的情形，例如 $n\ge1$ 時 $s=q_{n-1}\le q_n$。
4. **第 170 條的距離常數。** 原筆記先選兩個候選 $m,m+1$，各與 $\tau f$ 的距離不超過 $2$，再取首項係數較大者。形式化使用相同的常數 $2$，所以上界是 $2(2a+1)/a^2$。
5. **第 164 條用 $D\ge4$。** 原筆記用的是實二次無理數必有 $D\ge5$。形式化只假設 $D\ge4$，這是較弱的前提，所以結論更一般。
6. **第 164 條的根以韋達公式給出。** 前提為 $B=-A(\alpha+\beta)$、$C=A\alpha\beta$，且 $\alpha\ne\beta$。原筆記另要求 $P$ 是本原最小多項式，這只影響 $D$ 的定義，不影響推導。
7. **第 165 條的 $K_b$。** 原筆記只說 $K_b$ 只依賴 $b$。形式化給出具體取法 $K_b=Kb^2(1+4\log b/\log 2)$，並要求 $K\ge0$。
8. **第 171 條的互質。** 形式化證明 $P_0$ 的唯一根是 $p/q$，而 $P_2(p/q)=1/q^2\ne0$，所以兩者沒有共同根。這是互質的依據，但沒有寫成 `IsCoprime` 的多項式敘述。若你認為需要，請補上。

## 可能需要修正的地方

以下是我沒有把握一次通過的寫法，修正時可先看這些：

- `field_simp <;> ring`：`abs_value_le`、`eval_shift`、`properties_of_index` 的最後一步。若 `field_simp` 的正規形與預期不同，可改為手動通分。
- `basisMatrix_det`：`simp [basisMatrix, coefA, coefB, coefC]` 後接 `ring`。若 `simp` 把矩陣元素展開成其他形式，可改用 `Matrix.of_apply`、`Matrix.cons_val` 等引理逐步改寫。
- `not_isSquare_sq_add_four_mul`：用 `omega` 處理含 `|n|` 的線性式。若 `omega` 不接受 `|n|`，可先 `obtain ⟨m, hm⟩` 取 `m = |n|` 再處理。
- `nlinarith` 的幾處提示項，例如 `abs_coefA_le`、`height_le_abs_leading`、`error_lower_bound`。
- `choose_pair` 中三種情形的 `rw [Int.cast_one, ...]`。

修好並編譯通過後，請把修改過的證明與 `#print axioms` 輸出一起回報。

Claude
