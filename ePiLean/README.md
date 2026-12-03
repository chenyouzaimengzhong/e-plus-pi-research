# e 與 π 研究的 Lean 形式化

[驗證索引](INDEX.md) 對應研究總表的 179 個編號，並連到每個條目的原始敘述。索引與模組註解記錄 Lean 證明涵蓋的範圍。只有完整證明通過 Lean 檢查的條目才可標記為完整驗證。

## 如何建置

安裝 Elan 後，在本資料夾執行以下命令。既有環境若使用 WSL，請在 WSL 終端內進入此資料夾。

```sh
lake update
lake exe cache get
lake build
```

`lean-toolchain` 固定使用 Lean 4.36.0。`lakefile.toml` 固定提供 Lindemann–Weierstrass 形式化證明的 Diaz 版本，`lake-manifest.json` 記錄包含 Mathlib 的相依版本。

`EPi.lean` 是專案入口。個別模組末尾的 `#print axioms` 用於核對證明的公理依賴。既有相位判準存於 `EPi/ExpSumCriteria.lean`，以便舊研究筆記仍可使用原來的連結。

## 索引狀態

- **完整驗證**表示該條列出的內容已有 Lean 證明並通過檢查。
- **部分驗證**附上已證的公式與剩下的推導。
- **撰寫中**與**待形式化**記錄尚需完成的工作。
