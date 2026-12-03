# $e+\pi$ 的無理性與超越性：研究筆記

整理日期：2026 年 11 月 22 日。以下令 $S=e+\pi$，並以 $\|x\|=\min_{m\in\mathbb Z}|x-m|$ 表示 $x$ 到最近整數的距離。

**結論。** 目前仍不知道 $S$ 是否為無理數，更未證出它是超越數。這次討論得到兩類成果：一是無條件成立的定理，例如 $S$ 與 $e^e$ 至少有一個超越；二是可以推出 $S$ 無理的具體判準。連分數遞推已對實際的 $\pi$ 得到無條件下界，但下界所保證的索引，與反證所需的索引之間仍有缺口。[公開問題紀錄](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Irrational.lean#L42-L48)

| 路線 | 已證到哪一步 | 原題還缺什麼 |
|---|---|---|
| 超越數定理 | $S$ 與 $e\pi$ 至少一個超越；$S$ 與 $e^e$ 也至少一個超越 | 兩個結論都容許 $S$ 有理 |
| 餘弦與切比雪夫多項式 | 若 $S=p/q$，就有一條特定的多項式等式 | 尚無法排除所有互質正整數 $p,q$ |
| $\pi$ 的正規連分數 | 若 $S=a/b$，其大部分商循環線性增長，每個固定且大於 $2b^2$ 的值在尾段至多出現 $2b^2$ 次 | 尚未證實 $\pi$ 有無界的部分商值各自無窮重複 |
| 對數加權級數 | 若 $S$ 有理，$F_s(\pi)$ 恰在 $s\ge3$ 時收斂 | 尚未證出 $\pi$ 的門檻與 $e$ 不同 |
| $e$ 的特殊分母 | 得到有理線性關係的雙向判準、階乘索引的必要極限，以及每四個連續索引的下界 | 尚未把下界落到無窮多個階乘索引上 |
| 階乘進位 | $S$ 無理等價於 $a_n\ne n-2$ 無窮多次 | 已精確核算到第 25,001 位，仍需無窮多個位置的證據 |

**Lean 驗證狀態。** 第十四節的 [Lean 形式化紀錄](#lean-形式化紀錄) 逐項標出已通過 Lean 檢查的七個結論，並連到對應證明。

## 一、超越數定理能推出什麼

**和與積。** 若 $S$ 和 $e\pi$ 都是代數數，則 $e,\pi$ 是 $X^2-SX+e\pi$ 的兩根，因而都是代數數，矛盾。所以 $S$ 與 $e\pi$ 至少一個超越。

**Baker 定理。** 若 $b=e^e$ 是代數數，取 $b$ 的實對數 $\log b=e$，並取 $\log(-1)=i\pi$。此時
$$
S=\log b-i\log(-1)>0.
$$
這是代數數的對數所成的非零代數係數線性組合，依 Baker 定理必為超越數。因此 **$S$ 與 $e^e$ 至少一個超越**。若從 $S$ 有理出發，這段推導只會迫使 $e^e$ 超越，還沒有矛盾。[Baker 原論文](https://www.cambridge.org/core/journals/mathematika/article/abs/linear-forms-in-the-logarithms-of-algebraic-numbers-iii/C3A7D8C6F454E237D6A3FBAD8DBD006D)

**代數獨立。** Nesterenko 已證 $\pi$ 與 $e^\pi$ 代數獨立。若 $S=r\in\mathbb Q$，代入 $\pi=r-e$，便可推出 $e$ 與 $e^\pi$ 也代數獨立，這仍與有理數假設相容。另一條更強的路線要用尚未證明的 Schanuel 猜想：對 $1,i\pi$ 使用該猜想，因 $\exp(1)=e$、$\exp(i\pi)=-1$，可推出 $e,\pi$ 代數獨立，從而推出 $S$ 超越。最後一步是因為若 $S$ 有最小多項式 $f$，便有非零多項式關係 $f(e+\pi)=0$。[Nesterenko 定理的敘述](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AWSLecture3.pdf)；[Schanuel 猜想及其推論](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/MichelWaldschmidtIntroductionTranscendentalNumbersPart8.pdf)

## 二、三角函數路線：把有理數假設變成多項式等式

令 $T_n$ 為滿足 $T_n(\cos x)=\cos(nx)$ 的切比雪夫多項式。若 $S=p/q$ 且 $p,q$ 為互質正整數，則 $qe=p-q\pi$，所以
$$
T_q(\cos e)=(-1)^qT_p(\cos 1).
$$
排除所有此類等式就足以證明 $S$ 無理。反推時必須保留餘弦的正負號與週期：等式成立等價於存在 $\varepsilon\in\{-1,1\}$ 和 $k\in\mathbb Z$ 使
$$
e=\varepsilon\frac pq+\left(1+\frac{2k}{q}\right)\pi.
$$
由於 $1,\pi$ 在 $\mathbb Q$ 上線性獨立，上式中的有理常數項唯一，故互質正整數候選 $(p,q)$ 至多有一對。若找到一對，$k=-q$ 時 $S$ 有理；其他情形 $S$ 是有理數加上非零有理數倍的 $\pi$，所以超越。**候選唯一，仍不代表它存在。**

另外，若 $S$ 是代數無理數，則 $i,iS$ 是在 $\mathbb Q$ 上線性獨立的代數數。Lindemann–Weierstrass 定理給出 $\exp(i),\exp(iS)$ 代數獨立。由 $\exp(ie)=-\exp(iS)$，以及 $\exp(i\theta)$ 滿足 $X^2-2\cos(\theta)X+1=0$，可推知 $\cos 1,\cos e$ 也代數獨立。這一步以 $S$ 已是代數無理數為前提，不能用來反證 $S$ 有理。[Lindemann–Weierstrass 定理的代數獨立形式](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SurveyTrdceEllipt2005.pdf)

## 三、連分數與有理逼近

Euler 的展開是
$$
e=[2;\,1,2,1,\;1,4,1,\;1,6,1,\ldots].
$$
若 $S=p/q$，則 $\pi=(p-qe)/q$ 是 $e$ 的整係數分式線性變換。由 Perron 定理，$\pi=[a_0;a_1,\ldots]$ 的尾部也可按某個固定長度 $h$ 分組，每個位置都是組號 $k$ 的整係數仿射函數：
$$
a_{N+j+kh}=u_jk+v_j,\qquad 0\le j<h,\quad k\ge0.
$$
因此 $a_{n+2h}\equiv a_n\pmod 2$ 對所有 $n\ge N$ 都成立。**證出 $\pi$ 的部分商奇偶性不會最終週期重複，就足以證出 $S$ 無理。** [Stambul 論文，第 141 頁](https://matwbn.icm.edu.pl/ksiazki/aa/aa80/aa8023.pdf)

本次有限計算使用 Machin 公式 $\pi=16\arctan(1/5)-4\arctan(1/239)$ 的有理數上下界。每次只在上下界給出相同整數部分時才讀取下一個部分商，得到前 1024 項（從 $a_0=3$ 起算）。對每個 $1\le h\le128$，都在 $512\le n\le521$ 找到 $a_n$ 與 $a_{n+2h}$ 奇偶不同的位置。因此若上述規律成立，必有 **$N>512$ 或 $h>128$**。這個計算沒有給 $N$ 或 $h$ 的全域上界。

另一路是比較有理逼近的精度。Davis 給出 $e$ 的好逼近，其誤差可達 $\log\log q/(q^2\log q)$ 的量級。若 $S=a/b$，每個對 $e$ 的逼近 $p/q$ 都給出對 $\pi$ 的逼近 $(aq-bp)/(bq)$，誤差相同。這與對每個固定 $\varepsilon>0$ 最終成立的 $q^{-2-\varepsilon}$ 下界相容，因為對數因子衰減得比任何固定負冪都慢。[Davis 的有理逼近結果](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S1446788700021480)；[$\pi$ 的逼近下界預印本，定理 1.1](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex#L60-L73)

## 四、對數加權級數的精確門檻

對無理數 $x$ 及 $s>0$，定義
$$
F_s(x)=\sum_{n=2}^{\infty}
 \frac{1}{n^2(\log n)^s\|nx\|^2}.
$$

**有理平移和取負號都保留收斂性。** 若 $y=x+a/b$，則 $\|bnx\|=\|bny\|\le b\|ny\|$。所以 $F_s(y)$ 的第 $n$ 項至多是 $F_s(x)$ 的第 $bn$ 項乘上 $b^4(\log(bn)/\log n)^s$；對固定 $b,s$，此因子一致有界。反向交換 $x,y$ 即可。

**在 $e$ 處，$F_s(e)$ 收斂當且僅當 $s\ge3$。** 設 $q_j$ 為全部正規連分數收斂分數的分母。把級數按 $q_j\le n<q_{j+1}$ 分塊，略過最初幾項，每塊總和與
$$
\frac{(q_{j+1}/q_j)^2}{(\log q_j)^s}
$$
相差至多上下兩個固定的正常數倍。下界來自首項。上界來自最佳逼近性質：該塊各點 $nx\bmod 1$ 連同 $0$ 在圓上至少相隔 $\|q_jx\|$，且 $q_{j+1}<1/\|q_jx\|<q_{j+1}+q_j$。按到零的距離分層，再用 $\sum_{m\ge1}m^{-2}<\infty$ 即得。[最佳逼近性質](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/sauer/geyer/Vorleseskripteab2012/ContinuedFraction-SS2021.pdf)

對 $e$ 而言，分母遞推給出 $\log q_j$ 與 $j\log j$ 同階。每三塊中，下一個部分商為 $2k$ 的那一塊，其貢獻與 $k^{2-s}/(\log k)^s$ 同階。這些塊的總和在 $s<3$ 時發散，在端點 $s=3$ 時則由 $\sum 1/[k(\log k)^3]$ 收斂。其餘塊在 $s\ge3$ 時也可求和。結合平移性質，得到
$$
S\in\mathbb Q\quad\Longrightarrow\quad
\bigl(F_s(\pi)<\infty\ \Longleftrightarrow\ s\ge3\bigr).
$$
因此證出 **$F_{5/2}(\pi)$ 收斂**或 **$F_3(\pi)$ 發散**，任一項都足以排除 $S$ 有理。對幾乎所有實數 $x$，$F_{5/2}(x)$ 確實收斂：令 $\delta_n=1/[n(\log n)^{5/4}]$，小值事件 $\|nx\|<\delta_n$ 在 $[0,1]$ 上的測度最終為 $2\delta_n$，可和；其餘部分第 $n$ 項的積分也至多為 $2\delta_n$。這個幾乎處處的結果仍未決定指定點 $\pi$。

**為什麼相同門檻無法反推？** 取 $\pi$ 任意有限段連分數開頭所決定的開區間 $I$。可選有理數 $r,t$ 使 $x=r-e$、$y=t+e$ 都落在 $I$。兩者對每個 $s$ 都有與 $e$ 相同的收斂性，但 $e+x=r$ 有理，$e+y=t+2e$ 超越。即使加上這段有限前綴，門檻相同仍容許兩種答案。

## 五、特殊分母：由逼近反推出精確等式

以下只取下一個部分商為 $2n$ 的收斂分數，記為 $P_n/Q_n$，與上一節的全部分母 $q_j$ 區分。其前四項為
$$
\frac31,\quad\frac{19}{7},\quad\frac{193}{71},\quad\frac{2721}{1001}.
$$
補上 $P_0=Q_0=1$ 後，分子與分母都滿足 $U_{n+1}=(4n+2)U_n+U_{n-1}$。相鄰兩組 $(Q_n,P_n)$ 的行列式交替為 $\pm2$，並且 $|Q_ne-P_n|<1/(2nQ_n)$。[Elsner、Komatsu 與 Shiokawa，第 394 頁](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.593.pdf)

**雙向判準。**
$$
\pi\in\mathbb Q+\mathbb Qe
\quad\Longleftrightarrow\quad
\exists\,b\in\mathbb Z_{>0},\qquad n\|bQ_n\pi\|\longrightarrow0.
$$
正向只須用 $b$ 清除兩個有理係數的分母，再代入 $|Q_ne-P_n|$ 的上界。反向取最接近 $bQ_n\pi$ 的整數 $M_n$。其捨入誤差是 $o(1/n)$，故整數
$$
M_{n+1}-(4n+2)M_n-M_{n-1}
$$
趨於零，從某項起必恆為零。以相鄰兩項解線性方程，再用同一個二階遞推，得到整段尾部 $M_n=uQ_n+vP_n$，其中 $2u,2v\in\mathbb Z$。除以 $Q_n$ 取極限，即得 $b\pi=u+ve$。

因此，若能找到這樣的 $b$ 並確定 $v$，則 $S=u/b+(1+v/b)e$。當 $v=-b$ 時 $S$ 有理，否則它是超越數。若所有正整數 $b$ 都不滿足極限條件，則 $1,e,\pi$ 在 $\mathbb Q$ 上線性獨立，特別有 $S$ 無理。

### 階乘索引消去了未知分母

假設 $S=a/b$。狀態 $(n,Q_n,Q_{n+1})\bmod b$ 的轉移是有限集合上的雙射，因為從新狀態可以由遞推反解舊狀態。因此它從初始狀態起就有某個週期 $T$。一旦 $m\ge T$，$n=m!$ 是週期的倍數，必有 $Q_n\equiv Q_0=1\pmod b$。此時
$$
(Q_n-1)\pi-e=(Q_n-1)\frac ab-P_n+(P_n-Q_ne).
$$
右側前兩項之和是整數，所以左側到最近整數的距離恰是 $|P_n-Q_ne|$。下一個部分商為 $2n$，故
$$
\frac{1}{2n+2}<Q_n|P_n-Q_ne|<\frac{1}{2n}.
$$
兩端乘上 $n$ 即得不含未知分母的必要條件
$$
\boxed{\quad S\in\mathbb Q\quad\Longrightarrow\quad
\lim_{m\to\infty}m!\,Q_{m!}\,
\bigl\|(Q_{m!}-1)\pi-e\bigr\|=\tfrac12.\quad}
$$

### 對實際的 $\pi$ 已證到的下界

令 $d_n=Q_n\pi-S=(Q_n-1)\pi-e$、$c_n=4n+2$。遞推給出 $d_{n+1}-c_nd_n-d_{n-1}=c_nS$。相鄰兩式相減，得到
$$
4S=d_{n+2}-(c_{n+1}+1)d_{n+1}+(c_n-1)d_n+d_{n-1}.
$$
各係數為整數且絕對值之和為 $8n+10$。取最近整數距離即得無條件估計
$$
\boxed{\quad\max_{n-1\le j\le n+2}\|Q_j\pi-S\|
\ \ge\ \frac{\|4S\|}{8n+10}.\quad}
$$
由 $5.859<S<5.861$ 知 $\|4S\|>0.436$。故每四個連續索引裡，都有一項距離至少達到 $1/n$ 的量級。

**最後的缺口在索引位置。** 即使把這四個索引取在 $m!$ 附近，達到下界的也可能只是它的鄰項。這兩種行為確實可以同時發生：將 $\pi$ 換成 $x=293/50-e$，則和是有理數 $293/50$，同一個四項下界的分子為 $0.44$，但充分大的階乘索引上仍有 $\|Q_{m!}x-293/50\|<1/(2m!Q_{m!})$。要由這條路線完成反證，仍須在**無窮多個階乘索引本身**證出與方框中極限不相容的估計。

## 另行檢查過的嘗試

- **直接使用 $e$ 的階乘級數。** 若 $S=a/b$，則對所有 $n\ge b$，$n!S$ 都是整數。設 $R_n=\sum_{j>n}n!/j!$，則 $n!e$ 的小數部分為 $R_n$，所以 $n!\pi$ 的小數部分必須恰為 $1-R_n$。這裡要求的是精確相等；只估出兩個小數部分接近，還不能排除有理數假設。本條使用 $n!\pi$，與上一節使用的 $Q_{m!}\pi$ 是兩個不同的序列。
- **把 $\pi$ 寫成函數值。** 由 $\exp(i\pi)=-1$ 或三角函數的零點可以改寫關係，但若代入點包含 $e$ 或 $\pi$，就必須重新檢查超越數定理對代數代入點的要求。這次檢查的函數值路線沒有給出所需的非零估計。
- **檢查聲稱已完成的反證。** 若關鍵步驟要先斷言某個正弦值非零，須先排除其引數為 $\pi$ 的整數倍；若那正是待證的線性關係，論證便是循環的。以有理逼近作反證時，也必須確認上下界適用於同一批分母，且確實互相衝突。

## 六、$\pi$ 的階乘進位：無理性的等價條件

令 $a_n=\lfloor n!\pi\rfloor-n\lfloor(n-1)!\pi\rfloor$（$n\ge2$），即 $\pi$ 在 $1/n!$ 位置的數字。它介於 $0$ 和 $n-1$ 之間。可得

$$
e+\pi\in\mathbb Q
\quad\Longleftrightarrow\quad a_n=n-2\ \text{對所有充分大的 }n\text{ 成立}
\quad\Longleftrightarrow\quad (n+1)(\lceil n!\pi\rceil-n!\pi)\longrightarrow1 .
$$

令 $t_n=\lceil n!\pi\rceil-n!\pi$。若 $S$ 有理，充分大的 $n$ 滿足 $n!S\in\mathbb Z$，故 $t_n=R_n=\sum_{j>n}n!/j!$。由 $(n+1)R_n=1+R_{n+1}$ 及 $R_n\to0$，得到上式的極限。反過來，若極限為 $1$，則 $t_{n+1}\to0$，故整數 $(n+1)t_n-t_{n+1}=n-a_{n+1}$ 趨於 $1$，從某項起必恆等於 $1$。

最後，若 $a_n=n-2$ 對所有 $n>N$ 成立，把 $\pi$ 和 $e$ 的階乘展開相加，兩者在 $N$ 之後的尾和恰為 $\sum_{n>N}(n-1)/n!=1/N!$，所以 $S$ 有理。這證明了全部等價關係。要證 $S$ 無理，現在只須也必須證明 **$a_n\ne n-2$ 出現無窮多次**。[階乘進位與 Cantor 展開](https://people.ohio.edu/diao/papers/Irrationality.pdf)

**有限證據。** 用 Machin 公式的有理上下界精確取整，在 $2\le n\le1000$ 的 999 個位置，只有 $n=2,53,85,128$ 滿足 $a_n=n-2$。例如 $a_{1000}=72$，而有理數假設在尾部要求的數字是 $998$。這一位也用另一個恆等式 $\pi=8\arctan(1/3)+4\arctan(1/7)$ 的有理上下界獨立核算。若 $S$ 的既約分母整除 $999!$，則 $999!S$ 和 $1000!S$ 都是整數，由相鄰兩項 $R_n$ 的遞推必有 $a_{1000}=998$，因此已排除所有這類分母。所有計算都只涉及有限位置，仍容許第 1000 位之後最終出現上述尾部規律。

### 偏離位置的間距與超越性

設 $c_n=a_n-(n-2)$。由 $\sum_{n=2}^{\infty}(n-1)/n!=1$ 可得恆等式

$$
S=6+\sum_{n=2}^{\infty}\frac{c_n}{n!}.
$$

若 $c_n\ne0$ 的位置無窮多，依序記為 $N_1<N_2<\cdots$。上一節的等價條件已保證 $S$ 無理。截到 $N_k$ 所得的有理數 $R_k$，其既約分母 $q_k$ 整除 $N_k!$。下一個非零項在 $M=N_{k+1}$，而 $|c_n|\le n-1$，故

$$
0<|S-R_k|\le\sum_{n=M}^{\infty}\frac{n-1}{n!}=\frac1{(M-1)!}.
$$

若 $\limsup_{k\to\infty}N_{k+1}/N_k>2$，便存在固定 $\delta>0$，使 $M\ge(2+\delta)N_k$ 無窮多次。由 $\log(n!)\sim n\log n$，沿這些位置最終有 $(M-1)!>(N_k!)^{2+\delta/2}$，故 $|S-R_k|<q_k^{-2-\delta/2}$。因 $R_k\to S$ 且 $S$ 無理，這給出無窮多個不同的有理逼近。Roth 定理排除代數無理數有此性質，故在此間距假設下 **$S$ 超越**。若上述比值的上極限為無窮大，同一論證給出任意大的逼近指數，此時 $S$ 更是 Liouville 數。[Roth 原論文](https://www.cambridge.org/core/journals/mathematika/article/rational-approximations-to-algebraic-numbers/EFB89E2873019B246F004FAA06E05A7F)

這是充分條件。只要偏離位置無窮多，無理性便已成立；使用 Roth 定理則另需證明上述長間隔出現無窮多次。前 1000 位的計算對後一條件沒有提供無窮尾部的估計。

### 偏離數字若滿足固定線性遞推

仍取 $c_n=a_n-(n-2)$，並設 $c_0=c_1=0$。假設從某項起，$c_n$ 滿足一條固定有限階、常係數為有理數的齊次線性遞推。則 **$S$ 有理或超越**；在此假設下，若 $c_n\ne0$ 無窮多次，$S$ 必超越。這個推論也適用於最終週期的 $c_n$，對偏離位置的間距沒有要求。

證明用兩種不同的生成函數。遞推使普通生成函數 $C(z)=\sum c_nz^n$ 為有理函數。在代數數域上作部分分式分解，多項式部保有有理係數，其餘每一項形如 $A/(1-\lambda z)^j$，其中 $\lambda$ 是非零代數數。此項對應的數列是 $A\binom{n+j-1}{j-1}\lambda^n$。在指數生成函數 $\sum c_nz^n/n!$ 中，以 $z=1$ 求值，將二項式多項式展成降階乘，再用 $\sum_{n\ge m}n(n-1)\cdots(n-m+1)\lambda^n/n!=\lambda^m\exp(\lambda)$，便得到

$$
S=6+\sum_{n\ge0}\frac{c_n}{n!}=r+\sum_{\lambda} B_\lambda\exp(\lambda),
$$

其中 $r$ 有理，$B_\lambda$ 是代數數，同一個 $\lambda$ 的項已合併。由 Lindemann–Weierstrass 定理，對相異代數數 $0,\lambda_1,\ldots,\lambda_h$，其指數值在代數數域上線性獨立。因此若 $S$ 是代數數，所有 $B_\lambda$ 必須為零，從而 $S=r$ 有理。再由第六節的階乘位判準，若偏離無窮多次，此種抵消便不可能。[Lindemann–Weierstrass 定理，見 Waldschmidt 定理 6](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SurveyTrdceEllipt2005.pdf)

**檢查實際數字。** 以第 873 至 999 位構造整數矩陣 $H_{ij}=c_{873+i+j}$（$0\le i,j<64$），計得 $\det H\equiv176\pmod{1009}$。兩次檢查分別用不同的反正切公式給出嚴格的數字區間，並分別以模消去和整數 Bareiss 消去求行列式。若存在 $d\le63$ 和固定有理數 $u_0,\ldots,u_{d-1}$，使 $c_{n+d}=\sum_{j=0}^{d-1}u_jc_{n+j}$ 對所有 $n\ge873$ 成立，則矩陣第 $d+1$ 欄是前 $d$ 欄的線性組合，與非零行列式矛盾。這排除了上述階數及起點的遞推。更晚開始或更高階的遞推仍有可能，有限區塊也無法證明偏離無窮多次。

### 階乘位生成函數的分類

對任意實數 $x$，令 $d_n=\lfloor n!x\rfloor-n\lfloor(n-1)!x\rfloor$，並考察 $A_x(z)=\sum_{n\ge2}d_nz^n$。由定義，$0\le d_n<n$，而望遠鏡求和給出 $x=\lfloor x\rfloor+\sum_{n\ge2}d_n/n!$。可證下列精確等價：

$$
A_x(z)\text{ 是有理函數}
\quad\Longleftrightarrow\quad
x=r+\sum_{n\ge0}\frac{u_n}{n!},
\quad r\in\mathbb Q,\quad (u_n)_{n\ge0}\text{ 是有理數值的週期數列}.
$$

**正向。** 有理生成函數使 $(d_n)$ 的各次左移張成有限維有理向量空間 $V$。可取有限個座標，使投影在 $V$ 上單射，故 $V$ 中的整數數列構成有限生成的整數格。這個格由於包含所有整數左移而跨滿 $V$，並受左移保持，所以左移的特徵多項式是首一整係數多項式。$V$ 複化後的每個數列仍是 $O(n)$。左移特徵值為 $\lambda$ 的非零特徵數列形如 $v_0\lambda^n$，因此所有特徵值的模至多為一。Kronecker 定理給出非零特徵值都是單位根。除去有限前綴後，在每個適當的剩餘類上，$d_n$ 都是 $n$ 的多項式。因 $d_n=O(n)$，該多項式至多一次，其係數為有理數。因此最終可寫為 $d_n=v_n n+w_n$，其中 $v_n,w_n$ 為有理週期數列。把有限修正吸收入 $r$，再用 $\sum_{n\ge1}nv_n/n!=\sum_{n\ge0}v_{n+1}/n!$，即得右側形式。

**反向。** 假設已知右側表示。令 $D$ 為 $r$ 與全部 $u_n$ 的共同分母，令 $M$ 為 $u_n$ 的週期。設

$$
U_n=n!\sum_{j=0}^n\frac{u_j}{j!},\qquad
T_n=n!\sum_{j>n}\frac{u_j}{j!},\qquad f_n=\{U_n\}.
$$

當 $j\le n-D$，乘積 $n!/j!$ 含 $D$ 個連續整數，故 $u_jn!/j!$ 是整數。其餘有限項的分數部分只依賴 $n\bmod\operatorname{lcm}(D,M)$。所以 $f_n$ 最終週期，且取值於 $(1/D)\mathbb Z$。同時 $T_n=O(1/n)$。若 $f_n>0$，充分大時 $h_n=\lfloor f_n+T_n\rfloor=0$。若 $f_n=0$，則除非 $u_n$ 恆為零，$T_n$ 的符號最終等於其第一個非零項的符號，因剩餘項與首項的比值絕對值為 $O(1/n)$。第一個非零項的符號只依賴 $n\bmod M$，故 $h_n$ 也最終週期。最後由 $n!r$ 最終為整數得

$$
d_n=u_n-f_n+h_n+n(f_{n-1}-h_{n-1}).
$$

右側在每個剩餘類上最終為一次式或常數，因此其普通生成函數為有理函數。

**套用到原題。** 令 $C(z)=\sum_{n\ge2}(a_n-(n-2))z^n$ 為 $\pi$ 的階乘位偏差生成函數。因所減的級數為有理函數，$C$ 是否有理與 $A_\pi$ 是否有理等價。週期數列的有限 Fourier 展開把 $\sum u_n/n!$ 寫成代數係數的有限和 $\sum_\zeta b_\zeta e^\zeta$，其中 $\zeta$ 遍歷單位根。由 Lindemann–Weierstrass 定理，把兩個可能的週期取共同倍數後，表示式的有理常數和週期數列均唯一。把 $e$ 加入只會改變 $\zeta=1$ 的係數。若所得的 $S$ 是代數數，由同一定理，所有指數項必須抵消，故 $S$ 必為有理數。此前已證 $S$ 有理等價於 $C$ 是多項式。因而 **$C$ 若為有理函數且有極點，$S$ 必超越**。[Lindemann–Weierstrass 定理的線性形式](https://arxiv.org/abs/2306.14352)

若 $C$ 為非多項式，其整係數有 $O(n)$ 上界且無窮多項非零，所以收斂半徑恰為一。Pólya–Carlson 定理遂給出完整三分。$C$ 可以是多項式，此時 $S$ 有理。$C$ 可以是有極點的有理函數，此時 $S$ 超越。其餘情形下，單位圓是 $C$ 的自然邊界，亦即任何圓周點都無法解析延拓。這也把上一段的常係數遞推條件擴大到任意固定有限階的多項式係數線性遞推，因為對應的普通生成函數滿足線性微分方程，只可能有有限個候選奇點，無法有整圈的自然邊界。**只要對實際的 $C$ 證出單位圓上任一奇點，就能排除第一種情形。** 目前還沒有證出這個奇點。[Pólya–Carlson 定理與推廣](https://arxiv.org/abs/2206.00862)

### 用階乘餘量定位單位圓上的奇點

令 $t_n=\lceil n!\pi\rceil-n!\pi$，$T(z)=\sum_{n\ge1}t_nz^n$。由 $a_n-(n-2)=1-nt_{n-1}+t_n$，對 $|z|<1$ 有精確恆等式

$$
C(z)=\frac{z^2}{1-z}-t_1z+(1-z)T(z)-z^2T'(z).
$$

若 $t_n$ 的 Cesàro 平均趨於 $\ell>0$，則 $(1-r)^2T'(r)\to\ell$（$r\uparrow1$）。為證此式，令 $U_n=\sum_{j\le n}t_j=\ell n+o(n)$，把 $T(r)=(1-r)\sum_{n\ge1}U_n r^n$ 求導，乘上 $(1-r)^2$。線性主項給出 $\ell$，誤差可由固定前綴與任意小倍數的 $n$ 分別控制。因此 $(1-r)^2C(r)\to-\ell$，使 $1$ 成為 $C$ 的奇點，足以推出 $e+\pi$ 無理。

若只要無理性，其實 $\limsup_{N\to\infty}N^{-1}\sum_{n\le N}t_n>0$ 就足夠，因 $S$ 有理會給出 $t_n\sim1/n$。目前未查到能對 $\pi$ 證明上述平均條件的定理。文獻也把某些階乘子列的均勻分布列為猜想。[關於 $\{\pi(2n+1)!\}$ 的問題](https://mathoverflow.net/questions/395069/conjecture-the-sequence-%CF%802n1-is-equidistributed-in-the-interval-0-1)

### 階乘餘量的單調性與最佳跳幅門檻

對任意實數 $x$，令 $t_n(x)=\lceil n!x\rceil-n!x$，並令 $k_n=(n+1)t_n(x)-t_{n+1}(x)$。由天花板函數可知 $k_n$ 是 $0$ 到 $n$ 之間的整數。簡寫 $\Delta t_n=t_{n+1}(x)-t_n(x)$，有

$$
k_{n+1}-k_n=(n+1)\Delta t_n+2t_{n+1}(x)-t_{n+2}(x).
$$

**最終非增的分類。** 若 $t_n(x)$ 從某項起非增，則其極限 $L<1$，因為每個 $t_n(x)<1$。所以上式右邊最終小於 $1$，從而整數 $k_n$ 最終非增。它有下界 $0$，故最終等於某個整數 $m\ge0$。將遞推除以 $(n+1)!$ 並望遠鏡求和，得到

$$
t_n(x)=mR_n,\qquad
R_n=\sum_{j>n}\frac{n!}{j!}.
$$

由於 $R_n=n!e-\sum_{j\le n}n!/j!$，可得 $n!(x+me)$ 為整數，即 $x+me\in\mathbb Q$。反過來，若 $x+me\in\mathbb Q$ 且 $m\ge0$，從某項起便有 $t_n(x)=mR_n$，而 $R_n$ 嚴格遞減。對無理 $x$，$t_n(-x)=1-t_n(x)$，所以任一方向的最終單調性等價於 $x\in\mathbb Q+\mathbb Ze$。有理 $x$ 的餘量最終為零，也符合此分類。

**必要跳幅的銳利常數。** 對任意實數 $x$，還有

$$
\limsup_{n\to\infty}n|\Delta t_n|<\tfrac12
\quad\Longleftrightarrow\quad
x\in\mathbb Q+\mathbb Ze .
$$

正向選一個介於上極限與 $1/2$ 之間的 $\alpha$。由整數差的公式，$k_{n+1}-k_n$ 與 $t_{n+1}(x)$ 的距離最終小於 $\alpha$，因此整數差只能取 $0,1$，而 $t_n(x)$ 只落在 $[0,\alpha]$ 和 $[1-\alpha,1]$。因 $\Delta t_n\to0$，它最終只能留在其中一個區間。留在下側使 $k_n$ 最終常數，留在上側則對 $-x$ 得到同一結論。反向由上述 $mR_n$ 形式及 $nR_n\to1$ 直接得到 $n|\Delta t_n|\to0$。

常數 $1/2$ 可達到。取 $k_n=\lfloor n/2\rfloor$，令 $x=-\sum_{n\ge1}k_n/(n+1)!=(e+e^{-1})/4-1$。其餘量為 $t_n(x)=n!\sum_{j\ge n}k_j/(j+1)!$，確實介於 $0$ 與 $1$，且趨於 $1/2$。整數差 $k_{n+1}-k_n$ 在 $0,1$ 之間交替，代回公式得 $n|\Delta t_n|\to1/2$。而 $e$ 的超越性排除 $x\in\mathbb Q+\mathbb Ze$，否則將等式乘上 $e$ 就會給出一個非零的有理係數二次方程。

套回 $\pi$，若 $S$ 有理，$t_n(\pi)$ 必最終非增。因此**只要證明 $t_{n+1}(\pi)>t_n(\pi)$ 發生無窮多次，就能證明 $e+\pi$ 無理**。即使另外知道 $t_n(\pi)\to0$，若 $\pi$ 不屬於任何 $r-me$（$r\in\mathbb Q$、整數 $m\ge0$），也必有 $\limsup n\Delta t_n\ge1$。因在趨零情形下，$\limsup n\Delta t_n<1$ 仍使整數差最終不大於零。

用下節的嚴格區間逐對檢驗，前 25,000 個相鄰差有 12,502 次上升與 12,498 次下降。量 $n|\Delta t_n|$ 在其中 24,993 處大於 $1/2$，其餘七處小於 $1/2$。取模計算從 $\pi$ 的兩個有理端點的分數部分開始，每步乘 $n+1$ 並取分數部分。由於 $n!\pi$ 在這段的整數部分已全部確定，能直接用兩組端點的不等式嚴格判定每個差的方向和大小。這些資料依然只涵蓋有限索引。[相關階乘尾數研究](https://arxiv.org/abs/2606.17303)

### 前 1000 個位置能排除多小的分母

固定 $M=1000!$ 與 $K=\lfloor M\pi\rfloor$。只使用 $\pi$ 到 $1/1000!$ 為止的階乘前綴，加上已知的 $e$，可將 $S$ 限制在開區間 $I=(e+K/M,\ e+(K+1)/M)$。端點都是超越數，因此即使只按前綴考慮半開區間，也不會改變其中的有理數集合。

**精確整數計算。** $I$ 中既約分母最小的有理數記為 $p_*/q_*$。$q_*$ 有 1284 位，首 22 位為 $7461386325920649545263$，末 22 位為 $0093449220690093140724$。因此若 $S$ 有理，其既約分母必大於 $7.4613863259206495\times10^{1283}$。這涵蓋該界以下的所有分母，也涵蓋不能整除 $999!$ 的分母。

認證方法是找兩個分數 $a/b<c/d$，滿足 $bc-ad=1$、整個 $I$ 夾在兩者之間，且中項 $p_*/q_*=(a+c)/(b+d)$ 嚴格落在 $I$ 中。對區間內任意 $p/q$ 都有 $bp-aq\ge1$、$cq-dp\ge1$，故

$$
q=d(bp-aq)+b(cq-dp)\ge b+d.
$$

等號只能在兩個正整數都等於 $1$ 時成立，此時 $p/q$ 就是上述中項。取 $x=p_*/q_*-e$，則 $\lfloor Mx\rfloor=K$；故對這個前綴，最小分母界已經最優。再讀取第 1001 位可區分候選：$\pi$ 的該位為 $67$，$x$ 的該位為 $181$。因此對實際的 $S$，分母恰為 $q_*$ 的唯一區間內候選也已被排除。

**重算細節。** 對 $\pi$ 分別使用 $16\arctan(1/5)-4\arctan(1/239)$ 與 $8\arctan(1/3)+4\arctan(1/7)$，保留交錯級數餘項及逐項取整誤差。對 $e$ 的獨立檢查取 $E=\sum_{j=0}^{1100}1/j!$，使用 $E<e<E+1/(1100\cdot1100!)$。求得 $I$ 的有理外包區間 $(L,U)$ 後，從 $5/1,6/1$ 出發反覆取中項。若中項不大於 $L$，就以中項取代左端；若不小於 $U$，就取代右端。這保持行列式為 $1$。取得第一個外包區間內的中項後，再用 $e$ 的兩端界確認它嚴格落在 $I$ 的內包區間，最後以兩套獨立界限核對上述行列式、全部包含關係及第 1001 位。

此計算給出了有限前綴能支持的最小分母和再下一位的排除結果。要證明無理，仍需涵蓋無上界的所有分母。

### 前 25,000 個階乘位與新的分母下界

取 $N=25000$、$M=N!$、$D=2^{329439}$。以二分乘積合併計算 Chudnovsky 級數的相鄰部分和，分別保留 7,020 項與 7,021 項。其絕對項比小於 $3024/(640320^3/24)<1$，故相鄰部分和嚴格夾住級數值。以 $\lfloor D\sqrt{10005}\rfloor$ 和下一個整數夾住平方根，這一步用整數平方核對。分別用平方根下界除以正的級數上界、平方根上界除以級數下界，再向外取整，所得 $\pi$ 區間寬度為 $1/D$。另用 $16\arctan(1/5)-4\arctan(1/239)$ 及 $8\arctan(1/3)+4\arctan(1/7)$ 交叉核算。兩組反正切各取 70,946 與 20,850 項、103,933 與 58,678 項，並各加一項提供另一側的界。三組區間各自確定同一個 $\lfloor M\pi\rfloor$ 和 $\lfloor(N+1)!\pi\rfloor$。$e$ 則用截至 $n=25032$ 的階乘和，加上嚴格尾界 $1/(n\,n!)$，所得 $e$ 區間寬度也是 $1/D$。[Chudnovsky 級數的公式](https://flintlib.org/doc/algorithms/special-functions/constants.html)

令 $K=\lfloor M\pi\rfloor$、$I=(e+K/M,e+(K+1)/M)$。對兩個 $e$ 界形成的有理外包區間，以最大整數步長的 Stern–Brocot 搜索取得一對行列式為 $1$ 的外側分數。手續只需核對行列式、外側分數確實包住外包區間、中項嚴格位於內包區間。這些整數不等式均成立，故它們的中項 $p_*/q_*$ 是實際 $I$ 中最小分母的唯一有理數。$q_*$ 有 49,547 個十進位數字，首 25 位為 $2932857390562502765816892$，末 25 位為 $4264339808218420656051942$。再以 $e$ 的上下界確認，候選 $p_*/q_*-e$ 的第 25,001 個階乘位為 $24964$，而 $\pi$ 在同一位為 $14147$。因此若 $S$ 有理，其既約分母嚴格大於 $q_*$。

直接採用 $\pi$ 和 $e$ 的全精度有理區間相加，再驗證一次 Farey 行列式和包夾不等式，得到更大的有限界。所得中項的分母有 49,587 位，首 25 位為 $4275450402693913487249729$，末 25 位為 $2518437404413576839707230$。因此，**若 $e+\pi$ 是有理數，其既約分母大於 $4.2754\times10^{49586}$。** 這一步使用全精度外包區間，所以主張的是實際和的有限分母下界。

同一組有理界給出 $0.5023952832<\frac1{25001}\sum_{n=1}^{25001}t_n<0.5023952833$。計算用 $\lfloor n!\pi\rfloor=\lfloor\lfloor(N+1)!\pi\rfloor/((N+1)!/n!)\rfloor$ 回推，再用 $\sum_{n\le25001}t_n=\sum_{n\le25001}(\lfloor n!\pi\rfloor+1)-\pi\sum_{n\le25001}n!$ 分別代入 $\pi$ 的上、下界。這個有限平均仍無法決定平均值在無窮尾端的行為。

## 七、Niven 正積分在有理平移下的障礙

Niven 的無理性證明從 $\pi=a/b$ 推出一個正積分既是整數又小於 $1$。改從 $S=e+\pi=a/b$ 出發，取正整數 $a,b$，令

$$
f_n(x)=\frac{(bx)^n(a-be-bx)^n}{n!}
=\frac{b^{2n}}{n!}[x(\pi-x)]^n,\qquad
I_n=\int_0^\pi f_n(x)\sin x\,dx .
$$

由 $0<x(\pi-x)\le\pi^2/4$ 得 $0<I_n\le\pi(b^2\pi^2/4)^n/n!\to0$。令 $F_n=\sum_{k=0}^n(-1)^k f_n^{(2k)}$，則 $F_n''+F_n=f_n$。積分後用 $f_n(\pi-x)=f_n(x)$ 得 $I_n=2F_n(0)$。展開原點各階導數，每一項的階乘因子都是整數 $(n+j)!/n!$，所以 $I_n=P_n(e)$，其中 $P_n\in\mathbb Z[X]$。例子是

$$
P_2(X)=24b^4-2b^2(a-bX)^2,\qquad I_2=2b^4(12-\pi^2).
$$

對每個偶數 $n\ge2$，$P_n(X)$ 的最高次項只來自 $f_n^{(n)}(0)=b^n(a-bX)^n$，故 $P_n$ 的次數正好為 $n$。由 $e$ 超越，$P_n(e)$ 也是超越數。這說明即便假設 $e+\pi$ 有理，這一整列偶數索引仍無法提供 Niven 證明所需的正整數。[Niven 原論文（1947）](https://www.colorado.edu/amath/sites/default/files/attached-files/niven_pi_irrational_bams_1947.pdf)

**僅用次數與係數大小也不足。** 記 $H(P)$ 為係數絕對值的最大值。由二項展開及三角不等式可得 $\deg P_n\le n$、$H(P_n)\le 2(2n)![b(a+2b)]^n/n!$。對每個足夠大的 $n$，取 $e$ 的收斂分數 $p/q$，其中 $q$ 是不超過 $n$ 的最後一個收斂分母，下一分母大於 $n$。則 $0<|qe-p|<1/n$。多項式 $G_n(X)=(qX-p)^n$ 也符合上述次數與高度上限，因 $H(G_n)\le(4n)^n$，但其值滿足 $0<|G_n(e)|<n^{-n}$。相較之下，只積分 $[\pi/3,2\pi/3]$ 就得到

$$
I_n\ge\frac{\pi\sqrt3}{6}\frac{(2b^2\pi^2/9)^n}{n!}>n^{-n}
\qquad(n\text{ 充分大}).
$$

因此，在同樣次數和高度限制下，確實存在比實際積分還小的非零值。要使這條路構成反證，還需利用 $P_n$ 自身更特殊的算術性質。

### 與指數積分相加能否恢復整數性

將上一節的積分除以 $b^{2n}$，記 $J_n=\int_0^\pi h_n(x)\sin x\,dx$，其中 $h_n(x)=[x(\pi-x)]^n/n!$。直接積分得 $J_0=2,\ J_1=4$。對 $n\ge2$，

$$
h_n''=\pi^2h_{n-2}-(4n-2)h_{n-1},\qquad
J_n=(4n-2)J_{n-1}-\pi^2J_{n-2}.
$$

第二式用到 $h_n(0)=h_n(\pi)=0$ 以及兩次分部積分。因此每個 $J_n$ 都是 $\pi^2$ 的整係數多項式。由遞推歸納可知其次數至多為 $\lfloor n/2\rfloor$；$J_{2k}$ 中 $(\pi^2)^k$ 的係數恰為 $2(-1)^k$。所以這些正弦積分的有限有理線性組合恰好構成 $\mathbb Q[\pi^2]$。

再取任意 $g\in\mathbb Q[x]$。反覆分部積分給出 $\int_0^1 g(x)e^x\,dx=Ae+B$，其中 $A,B\in\mathbb Q$。兩類積分的有限有理線性組合於是形如 $P(\pi^2)+Ae+B$。假設 $S=s$ 是代數數。若該組合也是代數數 $t$，代入 $e=s-\pi$，可知代數係數多項式

$$
P(X^2)-AX+As+B-t
$$

在 $X=\pi$ 為零。因 $\pi$ 超越，它必是零多項式。比較一次項即得 $A=0$，再比較各個正偶次項得 $P$ 為常數。因此，這兩類積分的線性組合若取代數值，所得值早已是與有理數假設無關的有理常數。當 $A\ne0$ 時，指數端留下的一次項無法與對稱正弦積分的偶次項抵消。

結論限於上述對稱權重。例子 $\int_0^\pi x\sin x\,dx=\pi$ 表明非對稱權重可以產生一次項；單將它與 $\int_0^1e^x\,dx=e-1$ 相加，只會還原 $S-1$。要用這種方式反證，仍缺一列能控制分母、嚴格非零且夠小的混合積分。

## 八、有理和假設下的逼近門檻增長率

對 $\varepsilon>0$，令 $A(\varepsilon)$ 為最小整數 $A\ge2$，使每個整數 $q\ge A$ 與每個整數 $p$ 都有 $|\pi-p/q|\ge q^{-2-\varepsilon}$。第 017 組論文給出 $A(\varepsilon)$ 有限。本節推導有理和假設所要求的增長率。[第 017 組論文，定理 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex#L60-L73)

假設 $S=a/b$，其中 $a,b$ 互質且 $b>0$。沿第五節的 $e$ 收斂分數 $P_k/Q_k$，令

$$
g_k=\gcd(aQ_k-bP_k,bQ_k),\quad
g_*=\max_{k\ge1}g_k .
$$

有 $g_k\mid b^2$。因 $g_k$ 同時整除 $b^2Q_k$ 和 $b(aQ_k-bP_k)-a(bQ_k)=-b^2P_k$，而 $P_k,Q_k$ 互質。由第五節的可逆遞推，模 $b^2$ 的狀態 $(k,P_k,P_{k+1},Q_k,Q_{k+1})$ 有週期。因此 $g_k=g_*$ 在某個固定等差索引子列上成立。可證

$$
\lim_{\varepsilon\downarrow0}
\left(\varepsilon\log A(\varepsilon)-\log(1/\varepsilon)\right)
=\log(2g_*^2/b^2).
$$

**下界。** 令 $L=\log(1/\varepsilon)$、$C_0=\log4-1$、$C=\log(2g_*^2/b^2)$。遞推給出 $Q_{k+1}/Q_k=4k+2+O(1/k)$。取對數相加並用 Stirling 公式，得到 $\log Q_k=k(\log k+C_0)+O(\log k)$。給定 $\eta>0$，在 $g_k=g_*$ 的等差索引子列中，取與 $\varepsilon^{-1}[1+(C-C_0-\eta)/L]$ 相差有界的 $k$。反射分數 $(aQ_k-bP_k)/(bQ_k)$ 的既約分母是 $s_k=bQ_k/g_*$，且 $\varepsilon\log s_k=L+C-\eta+o(1)$。它對 $\pi$ 的誤差等於 $P_k/Q_k$ 對 $e$ 的誤差，嚴格小於 $1/(2kQ_k^2)$。因此當 $\varepsilon$ 充分小時，

$$
s_k^\varepsilon < 2k g_*^2/b^2,\qquad
\left|\pi-\frac{aQ_k-bP_k}{bQ_k}\right|<s_k^{-2-\varepsilon}.
$$

故 $A(\varepsilon)>s_k$。讓 $\eta$ 趨近零，得所需下極限。

**上界。** 取最大違例分母 $v=A(\varepsilon)-1$，並將其分數約分，再以 $x\mapsto a/b-x$ 轉回 $e$ 的既約逼近 $p/q$。兩個逼近誤差同為 $E<v^{-2-\varepsilon}$，且 $q\le bv$。由下界知 $\varepsilon\log v\ge L+O(1)$，故 $q^2E=O_b(\varepsilon)$。由 Legendre 的連分數判準，對充分小的 $\varepsilon$，$p/q$ 必為 $e$ 的收斂分數。若下一個部分商為 $1$，則 $q^2E>1/3$，故只能是下一個部分商為 $2k$ 的 $P_k/Q_k$。於是 $v=\ell bQ_k/g_k$，其中 $\ell$ 為正整數。由標準誤差下界 $Q_k^2E>1/(2k+2)$，得

$$
\varepsilon\log v<\log\!\left(\frac{(2k+2)g_k^2}{\ell^2 b^2}\right)
\le\log(2k+2)+2\log(g_*/b).
$$

由 $v\ge Q_k/b$ 和 $\log Q_k=k\log k+O(k)$ 可得 $\varepsilon k\le1+o(1)$。代回上式，得到 $\varepsilon\log v\le L+C+o(1)$。因 $v\to\infty$，將 $v$ 換成 $A(\varepsilon)=v+1$ 不影響極限。

特別地，有理和假設迫使 $\varepsilon\log A(\varepsilon)/\log(1/\varepsilon)\to1$。因此若能證明實際 $\pi$ 的門檻在某個 $\varepsilon\downarrow0$ 的子列上滿足 $A(\varepsilon)\le\exp(C'/\varepsilon)$，其中 $C'$ 是固定常數，就足以證明 $S$ 無理。第 017 組論文只給出各個固定 $\varepsilon>0$ 的門檻存在，本節的估計尚未得出這種無條件上界。

### 用連分數直接讀出門檻的上極限

設 $x$ 為無理性指數等於 $2$ 的無理數，$A_x(\varepsilon)$ 是同樣定義的最小整數門檻。令 $p_j/q_j$ 為 $x$ 的連分數收斂分數，$a_{j+1}$ 是下一個部分商，並設

$$
M(x)=\limsup_{j\to\infty}
\frac{a_{j+1}\log\log q_j}{\log q_j}.
$$

則有以下恆等式，取 $\log 0=-\infty$ 及 $\log(+\infty)=+\infty$：

$$
\limsup_{\varepsilon\downarrow0}
\left(\varepsilon\log A_x(\varepsilon)-\log(1/\varepsilon)\right)
=\log M(x).
$$

**下界。** 取 $0<B<M(x)$。無窮多個 $j$ 滿足 $a_{j+1}>Bt/\log t$，其中 $t=\log q_j$。對這些 $j$ 設 $y=\log(Bt/\log t)$ 及 $\varepsilon=y/t$。由於 $q_j^{\varepsilon}=Bt/\log t<a_{j+1}$，連分數誤差上界給出 $|x-p_j/q_j|<q_j^{-2-\varepsilon}$，故 $A_x(\varepsilon)>q_j$。此時 $\varepsilon\downarrow0$ 沿子列成立，且 $y-\log(t/y)\to\log B$。讓 $B$ 逼近 $M(x)$ 即得下界，亦涵蓋 $M(x)=+\infty$。

**上界。** 若 $M(x)$ 有限，取 $B>M(x)$，則對充分大的 $j$ 有 $a_{j+1}+2\le B\log q_j/\log\log q_j$。記 $L=\log(1/\varepsilon)$，並固定 $\eta>0$。假設某個違例分母 $v$ 滿足 $y=\varepsilon\log v\ge L+\log B+\eta$。設 $q\le v$ 為約分後的分母。由 $q^2|x-p/v|<v^{-\varepsilon}=O(\varepsilon)$，Legendre 判準給出該既約分數必為收斂分數 $p_j/q_j$，且沿 $\varepsilon\to0$ 的違例必有 $q=q_j\to\infty$。收斂分數誤差下界給出

$$
e^y< (q/v)^2(a_{j+1}+2)\le B\frac{\log v}{\log\log v}.
$$

最後一步使用 $u/\log u$ 在充分大的 $u$ 上遞增。換言之，$y-\log(y/\varepsilon)+\log\log(y/\varepsilon)<\log B$。左側在 $y\ge2$ 遞增，而且在 $y=L+\log B+\eta$ 時趨近 $\log B+\eta$，矛盾。因此對充分小的 $\varepsilon$，每個違例分母都低於這個門檻。最小整數門檻頂多比最大違例分母大一，這不影響上極限。依次令 $\eta\downarrow0$、$B\downarrow M(x)$ 即得上界。

套用到 $\pi$，若 $S=a/b$，本節前半部的結果便要求 $M(\pi)=2g_*^2/b^2$，是有限正數。若能對實際的 $\pi$ 證明 $M(\pi)=0$ 或 $M(\pi)=+\infty$，都足以排除 $S$ 有理。這裡要求的是 $\log q_j/\log\log q_j$ 尺度的部分商控制。第 017 組定理給出的 $a_{j+1}\le q_j^\delta$ 最終對每個固定 $\delta>0$ 成立，仍不足以判定 $M(\pi)$。

由連分數可以看出這個限制。固定任意有限前綴，接下來若逐項取 $a_{j+1}=\max(1,\lfloor B\log q_j/\log\log q_j\rfloor)$，其中 $B>0$，便得到 $M(x)=B$。若尾段全取 $1$，則 $M(x)=0$。若改取 $a_{j+1}=\max(1,\lfloor(\log q_j)^2\rfloor)$，則 $M(x)=+\infty$。這幾種構造的部分商都滿足 $\log a_{j+1}/\log q_j\to0$，故其無理性指數都是 $2$。因此，即使加上任意固定長度的連分數前綴，無理性指數也無法單獨確定 $M(x)$。

### 好逼近分母的質因數限制

沿用第五節的 $e$ 收斂分數 $P_k/Q_k$，補上 $P_{-1}=1$、$Q_{-1}=-1$，使遞推在 $k=0$ 也成立。對奇數 $m\ge3$，令

$$
B_k=\begin{pmatrix}4k+2&1\\1&0\end{pmatrix},
\qquad J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

若 $h=(m-1)/2$，則模 $m$ 有 $B_h=J$ 及 $B_{m-1-k}=JB_k^{-1}J$。依序消去中心兩側成對的矩陣，得到 $B_{m-1}\cdots B_0=J\bmod m$。因此 $(P_m,P_{m-1})\equiv(P_0,P_{-1})$，而 $(Q_m,Q_{m-1})\equiv-(Q_0,Q_{-1})$。係數的週期為 $m$，再用遞推即得 $P_{k+m}\equiv P_k$、$Q_{k+m}\equiv-Q_k\pmod m$。

模 $3$ 時 $Q_0,\ldots,Q_2$ 的餘數是 $1,1,1$。模 $5$ 時 $Q_0,\ldots,Q_4$ 的餘數是 $1,1,2,1,1$。由上述公式，往後的分母也都避開零餘數。模 $2$ 時遞推直接保證所有 $Q_k$ 為奇數。故 $\gcd(Q_k,30)=1$ 對每個 $k$ 成立。

假設 $S=a/b$ 是既約有理數。若 $p/q$ 是 $\pi$ 的既約有理逼近，且 $q^2|\pi-p/q|<1/(3b^2)$，將它反射為 $a/b-p/q$，其既約分母至多為 $bq$，逼近 $e$ 的誤差仍相同。對充分大的 $q$，Legendre 判準迫使反射值是 $e$ 的收斂分數，而收斂分數的誤差下界排除了下一個部分商為 $1$ 的情形。因而它必是某個 $P_k/Q_k$，且 $q=bQ_k/g_k$。對任意 $\ell\in\{2,3,5\}$，若 $\ell\mid b$，則 $aQ_k-bP_k$ 模 $\ell$ 非零，故 $\ell\nmid g_k$。若 $\ell\nmid b$，則 $bQ_k$ 已與 $\ell$ 互質。因此

$$
v_2(q)=v_2(b),\qquad v_3(q)=v_3(b),\qquad v_5(q)=v_5(b).
$$

這也表示前述公式中的 $g_*$ 與 $30$ 互質。若能對實際的 $\pi$ 找出兩條收斂分數子列，其下一個部分商都趨向無窮，但在 $2,3,5$ 中某一個質因數的分母估值互不相同，就足以證明 $S$ 無理。現有論證尚未建立任一對這樣的子列。

### 特殊分母的 \(p\) 進插值與 \(79^2\) 排除證書

對第五節的 \(P_k,Q_k\)，定義

$$
C_0(X)=1,\qquad
C_j(X)=\frac{1}{j!}\prod_{\ell=-j+1}^{j}(X+\ell)
=\frac{1}{j!}\prod_{\ell=0}^{j-1}\bigl(X(X+1)-\ell(\ell+1)\bigr).
$$

對非負整數 \(k\)，\(C_j(k)=0\) 只要 \(j>k\)。設 \(F_\pm(k)=\sum_{j\ge0}(\pm1)^j C_j(k)\)，則 \(P_k=F_+(k)\)、\(Q_k=(-1)^k F_-(k)\)。證明是直接相減得到 \(C_j(X+1)-C_j(X-1)=(4X+2)C_{j-1}(X)\)（\(j\ge1\)），再代入 \(k=-1,0\) 的初值。這給出與第五節相同的遞推。

**模 \(p^2\) 的線性化。** 取奇素數 \(p\)，在一個剩餘類上寫 \(X=r+pt\)，其中 \(0\le r<p\)。每個 \(C_j(r+pt)\) 的係數至少有 \(p\) 進估值 \(\lfloor2j/p\rfloor-v_p(j!)\)，因分子中至少有 \(\lfloor2j/p\rfloor\) 個因子可整體提出 \(p\)。此下界趨於無窮，所以級數在該類上給出係數趨零的 \(p\) 進冪級數。特別地，模 \(p\) 只需保留 \(0\le j\le(p-1)/2\)。

令 \(S_p(X)=\sum_{j=0}^{p-1}(-1)^j C_j(X)\)。模 \(p^2\) 時，\(j\ge p+(p+1)/2\) 的項都消失。對 \(j<2p\)，這是因為 \(\lfloor2j/p\rfloor\ge3\)、\(v_p(j!)=1\)。對 \(j\ge2p\)，令 \(m=\lfloor j/p\rfloor\)，上述估值下界至少為 \(m-v_p(m!)\ge2\)。對可能留下的 \(j=p+s\)，其中 \(0\le s\le(p-1)/2\)，先將額外的因子模 \(p\) 化簡，得到

$$
\frac{C_{p+s}(r+pt)}p
\equiv \frac{C_p(r+pt)}p C_s(r)\pmod p .
$$

理由是額外的因子模 \(p\) 恰給出 \(C_s\) 的分子，而 \(p!s!/(p+s)!\equiv1\pmod p\)。\(C_p\) 的分子共有兩個因子被 \(p\) 整除，分別是 \(pt\) 與 \(p(t+1)\)。其餘因子模 \(p\) 恰遍歷兩次所有非零餘數。Wilson 定理遂給 \(C_p(r+pt)/p\equiv-t(t+1)\pmod p\)。把這段尾和加回，得到係數逐項同餘

$$
F_-(r+pt)\equiv S_p(r)+ptS_p'(r)+p\,t(t+1)S_p(r)\pmod{p^2}.
$$

因此，若 \(S_p(r)\equiv0\pmod p\)，則 \(F_-(r+pt)/p\) 模 \(p\) 是 \(S_p(r)/p+tS_p'(r)\)。若斜率為單位，Hensel 引理給出唯一的根 \(\theta_r\in\mathbb Z_p\)，且對 \(k\equiv r\pmod p\) 有

$$
v_p(Q_k)=1+v_p\big((k-r)/p-\theta_r\big).
$$

最後一步可直接用冪級數差商證明，因模 \(p\) 的差商恆等於非零斜率。若斜率為零而常數項非零，該剩餘類的估值恆為一。

**\(p=79\) 的整數證書。** 由 \(Q_{-1}=-1,Q_0=1\) 逐項遞推模 \(79^2\)，在 \(0\le k<79\) 中只有 \(k=39\) 使 \(Q_k\equiv0\pmod{79}\)。核對值為 \(Q_{39}\equiv948=12\cdot79\pmod{79^2}\)、\(P_{39}\equiv56\pmod{79}\)，以及 \(\prod_{0\le k<79,\ k\ne39}Q_k\equiv42\pmod{79}\)。因所有 \(j<p\) 的 \(C_j\) 都是 \(X(X+1)\) 的多項式，\(S_{79}'(39)\equiv0\pmod{79}\)。而 \(S_{79}(39)=F_-(39)=-Q_{39}\)，除以 \(79\) 後是單位。故對全部索引，

$$
v_{79}(Q_k)=\begin{cases}1&k\equiv39\pmod{79},\\0&\text{其餘}.\end{cases}
$$

也用前節的反週期 \(Q_{k+79^2}\equiv-Q_k\pmod{79^2}\) 獨立核對。逐項掃描 \(0\le k<79^2\) 得到恰有 \(79\) 項被 \(79\) 整除，且零項被 \(79^2\) 整除。對照 \(p=7\)，根類是 \(2,4\)，斜率分別為 \(5,2\) 模 \(7\)，而第一次提升到 \(49\) 的索引為 \(18,30\)。因此 \(v_7(Q_k)\ge h\) 的索引對每個 \(h\ge1\) 都恰有兩個模 \(7^h\) 的剩餘類。

**對原題的限制。** 假設 \(S=a/b\) 既約。按分母排序，所有充分好的 \(\pi\) 逼近 \(q^2|\pi-p/q|<1/(3b^2)\) 的尾段，恰是第五節特殊收斂分數按 \(k\) 的順序反射後所得。逆向是 Legendre 判準，正向由反射誤差乘分母平方至多為 \(b^2/(2k)\) 得到。令 \(m=v_{79}(b)\)。若 \(m=0\)，反射分母被 \(79\) 整除的比例為 \(1/79\)，且估值不超過一。若 \(m=1\)，除可能的抵消外估值恆為一。抵消成零只在 \(k\equiv39\pmod{79}\) 且

$$
56(b/79)\equiv12a(-1)^{k-39}\pmod{79}
$$

時發生。兩個奇偶類至多有一個滿足，故零估值的比例為零或 \(1/158\)。若 \(m\ge2\)，由 \(v_{79}(Q_k)\le1\) 可見反射分子的估值恰是 \(v_{79}(Q_k)\)，約分後所有分母的估值都等於 \(m\)。因此若能找到兩列任意好的 \(\pi\) 逼近，其分母的 \(79\) 進估值不同且至少一列的估值達二，就能推出 \(S\) 無理。另一方面，對每個 \(h>v_7(b)\)，反射後 \(v_7(q)\ge h\) 恰等價於 \(v_7(Q_k)\ge h\)，所以前述好逼近中此事件的比例必為 \(2/7^h\)。

**對實際 \(\pi\) 的有限核對。** 以 \(10^{15500}\) 作定點尺度，分別用 \(16\arctan(1/5)-4\arctan(1/239)\) 與 \(8\arctan(1/3)+4\arctan(1/7)\) 夾住 \(\pi\)，逐項保留取整誤差及交錯餘項。兩組界都認證了從 \(a_0\) 到 \(a_{15073}\) 的連分數前綴。這段中，同時有已知下一項且分母被 \(79^2\) 整除的收斂分數恰有四個，索引為 \(3815,5568,8055,11864\)。其估值都恰為二，下一項依序是 \(2,5,1,1\)。這四個逼近的 \(q^2|\pi-p/q|\) 都大於 \(1/7\)，所以對任何 \(b\ge2\) 都達不到上面的好逼近門檻。所缺的仍是尾段中兼具高估值和任意好誤差的逼近。

### 兩種分母奇偶性在幾乎處處都會出現

可以用連分數的區間長度證明更一般的結果。對勒貝格幾乎所有實數 $x$，任意固定模數 $m\ge2$ 和餘數 $r$，都有無窮多個 $k$ 滿足

$$
q_{3k+2}\equiv r\pmod m,\qquad
a_{3k+3}\ge k\lceil\log(k+1)\rceil.
$$

給定前 $3k$ 個部分商後，利用分母遞推及相鄰分母互質，對每個質因數 $p\mid m$ 最多只須避開 $a_{3k+1}$ 模 $p$ 的一個餘數，就能使 $q_{3k+1}$ 與 $m$ 互質。中國剩餘定理允許在 $1,\ldots,m$ 中選擇這個部分商。再選 $a_{3k+2}\in\{1,\ldots,m\}$，即可使 $q_{3k+2}\equiv r\pmod m$。

這兩次選擇都有一致的正測度比例。固定一段連分數前綴後，令 $t\in(0,1)$ 是尚未讀取的尾數，$\rho$ 是最後兩個分母之比 $q_{j-1}/q_j$。分式線性變換給出該區間上 $t$ 的條件密度 $(1+\rho)/(1+\rho t)^2$，其值介於 $1/2$ 與 $2$。指定下一個部分商 $a\le m$ 對應長度 $1/[a(a+1)]$ 的尾數區間。要求下一個部分商至少為 $K$ 則對應長度 $1/K$。因此每個三位區塊成功的條件機率至少為 $c_m/K_k$，其中 $K_k=k\lceil\log(k+1)\rceil$，而 $c_m>0$ 與前綴無關。

因為 $\sum_k 1/K_k$ 發散，從任一固定區塊開始，始終失敗的機率至多是逐次條件化所得的乘積 $\prod_k(1-c_m/K_k)=0$。對起始區塊、模數及餘數取可數聯集，就得到上述結論。取 $m=2$ 的兩個餘數，便得到兩列奇偶不同且誤差乘上分母平方後趨近零的逼近。

用第三節的有理區間算法重算 $\pi$ 前 1024 個部分商，按收斂分母 $q_{n-1}$ 的奇偶性分類下一部分商 $a_n$。偶數分母的最大值是 $a_{669}=141$，奇數分母的最大值是 $a_{431}=20776$。因此已確認兩種分母都出現過很好的逼近。要把幾乎處處的結論用到原題，仍需證明 $\pi$ 在兩類分母上都有任意大的下一個部分商。

### 相鄰的兩個好逼近會給出矛盾

假設 $S=a/b$ 是既約有理數。取 $\pi$ 的兩個不同既約有理逼近。若兩者都滿足 $q^2|\pi-p/q|<1/(3b^2)$ 且分母充分大，按照前述反射法，兩者都可由 $e$ 的特殊收斂分數 $P_k/Q_k$ 得到。寫成

$$
\frac{p}{q}=\frac{(aQ_k-bP_k)/g_k}{bQ_k/g_k},
\qquad
\frac{p'}{q'}=\frac{(aQ_l-bP_l)/g_l}{bQ_l/g_l},
$$

其中 $g_k,g_l$ 都是奇數。分子分母的交叉行列式因此為

$$
pq'-p'q=\frac{b^2(P_lQ_k-P_kQ_l)}{g_kg_l}.
$$

由遞推知 $P_k,Q_k,P_l,Q_l$ 都是奇數，括號內的差必為偶數。因 $g_kg_l$ 是奇數，所得整數仍被 $2^{2v_2(b)+1}$ 整除。

設 $\pi$ 的收斂分數為 $p_j/q_j$。連續兩個收斂分數的交叉行列式是 $\pm1$，所以兩者無法同時滿足上述誤差界。若兩個收斂分數中間隔一個，交叉行列式的絕對值就是中間那一步的部分商 $a_{j+2}$。因此，以下任一項若能對 $\pi$ 證實，都能推出 $S$ 無理：

- $\min(a_{j+1},a_{j+2})$ 無界。
- 存在一列索引使 $\min(a_{j+1},a_{j+3})\to\infty$，且中間的 $a_{j+2}$ 都是奇數。

這兩個條件都要求對 $\pi$ 的部分商尾段證明一條無窮性質。到目前為止，連 $\pi$ 的部分商是否無界也仍是公開問題。[部分商無界問題紀錄](https://www.theoremdb.org/statements/P2848/)

### 有理和假設下的大部分商準週期

若 $S=a/b$ 為既約有理數，Perron 的定理已能推出 $\pi=a/b-e$ 的連分數部分商最終由常數與一次多項式循環生成。用上述特殊收斂分數可進一步定位大部分商，並寫出與分母 $b$ 有關的週期及增量。[Stambul 對 Perron 定理的敘述，第 141 頁](https://matwbn.icm.edu.pl/ksiazki/aa/aa80/aa8023.pdf)

取 $k>b^2$。$P_k/Q_k$ 的反射值記為 $p_{j(k)}/q_{j(k)}$。它的既約分母是 $bQ_k/g_k$，且誤差乘上該分母平方小於 $b^2/(2k)<1/2$，所以確為 $\pi$ 的收斂分數。反射分母隨 $k$ 嚴格增長，因 $Q_{k+1}/Q_k>4k+2$ 且 $1\le g_k\le b^2$。令

$$
T=\begin{pmatrix}-b&a\\0&b\end{pmatrix},\qquad
M_k=\begin{pmatrix}P_k&R_k\\Q_k&V_k\end{pmatrix},\qquad
\widetilde M_k=\begin{pmatrix}p_{j(k)}&p_{j(k)-1}\\q_{j(k)}&q_{j(k)-1}\end{pmatrix},
$$

其中 $R_k/V_k$ 是 $P_k/Q_k$ 在 $e$ 的正規連分數中的上一個收斂分數。兩個大部分商之間的連分數步驟給出 $R_k=(P_k+P_{k-1})/2$、$V_k=(Q_k+Q_{k-1})/2$。從反射第一欄與逼近誤差反號可得

$$
C_k=\widetilde M_k^{-1}T M_k
=\begin{pmatrix}g_k&h_k\\0&d_k\end{pmatrix},\qquad d_k=b^2/g_k.
$$

第二欄模 $d_k$ 給出 $T(R_k,V_k)^{\mathsf T}\equiv h_k(p_{j(k)},q_{j(k)})^{\mathsf T}$，而反射分數已約分，故決定唯一的 $h_k\bmod d_k$。由下排元素相等及 $0<q_{j(k)-1}/q_{j(k)}<1$，有 $g_kV_k/Q_k-d_k<h_k<g_kV_k/Q_k$。因 $V_k/Q_k=1/2+Q_{k-1}/(2Q_k)$，且 $k>b^2$ 時 $0<g_kQ_{k-1}/(2Q_k)<1/2$，這恰好選出該剩餘類在 $(g_k/2-d_k,g_k/2]$ 的代表。故 $C_k$ 可由相鄰的 $P,Q$ 模 $2b^2$ 算出。

模 $2^r$，$P,Q$ 的週期可取 $2^r$。令 $X_m=B_{m-1}\cdots B_0$，則 $X_2\equiv I\pmod 2$。對偶數 $m$，$B_{m+k}\equiv B_k\pmod{2m}$，所以若 $X_m\equiv I\pmod m$，就有 $X_{2m}\equiv X_m^2\equiv I\pmod{2m}$。由歸納得所述週期。結合上一節奇模數 $m$ 的週期 $2m$，中國剩餘定理給出模 $N=2b^2$ 可取週期 $N$。因此 $C_{k+N}=C_k$。

令 $t_k$ 是 $P_k/Q_k$ 後的完全商。$e$ 的展開給 $t_k=2k+1/2+\delta_k$，其中 $\delta_k=1/(4t_{k+1}+2)>0$。反射收斂分數後的完全商為 $(g_k t_k+h_k)/d_k$。因 $g_k\delta_k<1/2$，修正量不會越過下一個取整邊界。於是對每個 $k>b^2$，

$$
a_{j(k)+1}=\left\lfloor\frac{g_k(2k+1/2)+h_k}{d_k}\right\rfloor,
\qquad
a_{j(k+N)+1}-a_{j(k)+1}=4g_k^2.
$$

中間的部分商也可精確定位。令 $B(t)=\begin{pmatrix}t&1\\1&0\end{pmatrix}$。由 $M_{k+1}=M_k B(2k)B(1)^2$ 可得，去掉首個大部分商後，從 $j(k)+1$ 到 $j(k+1)$ 的轉移矩陣為

$$
D_k=B(a_{j(k)+1})^{-1}C_k B(2k)B(1)^2 C_{k+1}^{-1}.
$$

固定 $k\bmod N$，矩陣各元素都是 $k$ 的多項式。另一方面，$D_k$ 是一段正整數部分商的矩陣乘積，所有元素介於 $0$ 和 $(D_k)_{11}$ 之間，且 $(D_k)_{11}\le q_{j(k+1)}/q_{j(k)+1}=O_b(1)$。故每個剩餘類的 $D_k$ 為常矩陣，並唯一決定中間的部分商。有限連分數若有兩種寫法，它們的長度奇偶不同，可用行列式區分。

沿剩餘類取分母比值的極限，利用 $Q_{k+1}/Q_k\sim4k$ 及 $a_{j(k)+1}\sim 2g_k^2 k/b^2$，得到

$$
(D_k)_{11}=\frac{2b^2}{g_k g_{k+1}}\le 2b^2.
$$

所以中間每個部分商至多為 $2b^2$，其段長為 $O(\log(2b))$，因分母遞推的連續乘積至少按 Fibonacci 數列增長。$q_{j(b^2+1)}\le bQ_{b^2+1}$ 也以同一個 Fibonacci 界給出起始索引 $O(b^2\log(2b))$。總結而言，長度 $O(b^2\log(2b))$ 的準週期含 $2b^2$ 個大部分商席位，每個席位每輪增加對應的 $4g_k^2$。其餘席位原樣重複。

因此**若 $S=a/b$，每個固定的整數 $A>2b^2$ 在連分數尾段最多出現 $2b^2$ 次**。若能證出 $\pi$ 有任意大的固定部分商值各自出現無窮多次，便可排除所有 $b$。上述公式目前仍以 $S$ 有理為前提。

另用相鄰的 $e$ 收斂分數作有理上下界，取兩端反射後連分數的共同前綴。對 $1\le b\le12$、$6b\le a<7b$ 的全部 46 個既約有理平移，以整數運算核對共 6,898 個區塊的增量、中間詞及 $(D_k)_{11}$。

### 對數尺度上好逼近的全部有限極限

對既約分數 $p/q$（$q\ge3$），令

$$
W(p,q)=q^2\left|\pi-\frac pq\right|\frac{\log q}{\log\log q}.
$$

假設 $S=a/b$ 是既約有理數。令 $G_b$ 為反射約分因子 $g_k=\gcd(aQ_k-bP_k,bQ_k)$ 在模 $N=2b^2$ 的一個週期內所取的值集合。則 **隨分母趨於無窮時，既約分數的 $W$ 的全部有限極限恰為**

$$
\left\{\frac{b^2}{2g^2}:g\in G_b\right\}.
$$

證明先取任意 $W$ 有界、$q$ 趨於無窮的既約逼近。其 $q^2$ 乘誤差趨於零，因此前面的反射判準迫使這些分數最終來自 $P_k/Q_k$。反過來，每個充分大的 $k$ 都給出一個既約反射分數 $p_k/q_k$，其中 $q_k=bQ_k/g_k$。在 $e$ 端，完全商公式及 $V_k/Q_k=1/2+O(1/k)$ 給 $Q_k^2|e-P_k/Q_k|=1/(2k+1+O(1/k))$。再用 $\log Q_k=k(\log k+c_0)+O(\log k)$（$c_0=\log4-1$），得到

$$
W(p_k,q_k)=\frac{b^2}{2g_k^2}
\left(1-\frac{\log\log k-c_0}{\log k}
+O_b\!\left(\frac{(\log\log k)^2}{(\log k)^2}\right)\right).
$$

因此在每個固定剩餘類上，$W$ 都從下方趨近相應的極限。$g_k=1$ 至少在 $k\equiv0,1\pmod N$ 的兩類出現，因對應的 $Q_k$ 都模 $b^2$ 等於 $1$，而 $P_k$ 分別等於 $1,3$。這兩類奇偶相反，故最大有限極限 $b^2/2$ 可以由從 $\pi$ 上側及下側逼近的分數分別實現。若可無條件求得這個最大值，它會唯一決定假設的分母 $b$。[Davis 對 $e$ 的對數尺度逼近](https://doi.org/10.1017/S1446788700021480)

這也給出頻數限制。對固定 $T>0$，令 $N_\pi(X,T)$ 為 $3\le q\le X$ 且 $W(p,q)\le T$ 的既約分數個數。假設 $S=a/b$，則

$$
\lim_{X\to\infty}\frac{N_\pi(X,T)}{\log X/\log\log X}
=\frac1N\,\#\{k\bmod N:b^2/(2g_k^2)\le T\}.
$$

因為各極限從下方趨近，正好等於 $T$ 的剩餘類也要計入。$q_k$ 最終嚴格遞增且 $\log q_k\sim k\log k$，故分母不超過 $X$ 的索引個數漸近於 $\log X/\log\log X$。若右側為零，只有有限個既約候選。若允許未約分，有限極限則要乘上任意正整數的平方。證明是將 $q$ 寫成 $\ell$ 倍既約分母。$W$ 有界會使既約分母趨於無窮，並使 $\ell$ 有界，因既約的 $W$ 最終有正下界而 $\log q/\log\log q$ 最終遞增。取固定 $\ell$ 的子列時，額外的極限因子恰為 $\ell^2$。

在這個計數尺度上，對勒貝格幾乎所有 $x$，把 $\pi$ 換成 $x$ 所得的極限對每個固定 $T$ 都為零。理由是對固定 $q$，合格 $x\in[0,1]$ 的測度至多為 $2T\log\log q/(q\log q)$，故截至 $X$ 的期望計數為 $O_T((\log\log X)^2)$。取 $X_j=\exp(j^2)$，用 Markov 不等式及 Borel–Cantelli 引理，計數除以 $\log X_j/\log\log X_j$ 幾乎處處趨零。由計數的單調性及相鄰正規化因子的比值趨一，可補齊所有 $X$。對正整數 $T$ 取可數交集便涵蓋所有固定門檻。若能將這個零極限證到實際的 $\pi$，對所有 $T$ 成立，則會與有理和假設在 $T=b^2/2$ 所要求的極限 $1$ 矛盾。這一步目前仍未證出。

### 連分數的成長率、縮放分布與有界數字串

繼續反設 \(e+\pi=a/b\) 為既約有理數，\(b>0\)。沿用「大部分商準週期」的記號，令 \(N=2b^2\)，並令 \(J=j(k+N)-j(k)\) 為尾段一輪準週期所含的部分商數。\(J\) 與充分大的 \(k\) 無關，因每個剩餘類的中間詞長度固定。令 \(\rho=N/J\in(0,1]\)，便有 \(j(k)=k/\rho+O_{a,b}(1)\)。每一輪有 \(N\) 個隨 \(k\) 增長的位置，其餘部分商至多為 \(2b^2\)。

**所有收斂分母的兩項漸近式。** 若 \(q_n\) 是 \(\pi\) 的第 \(n\) 個收斂分數的分母，則

$$
\log q_n=\rho n\log n+\rho\bigl(\log(4\rho)-1\bigr)n+O_{a,b}(\log n).
$$

在 \(n=j(k)\) 時，由 \(q_{j(k)}=bQ_k/g_k\) 及 \(\log Q_k=k(\log k+\log4-1)+O(\log k)\) 得出。一般的 \(n\) 介於相鄰的 \(j(k)\) 和 \(j(k+1)\) 間，\(\log q_n\) 的變動至多為 \(\log(q_{j(k+1)}/q_{j(k)})=O_{a,b}(\log k)\)，且 \(k=\rho n+O_{a,b}(1)\)，故同一漸近式仍成立。特別是，如果能證明 \(\liminf_{n\to\infty}\log q_n/(n\log n)=0\)，就可排除有理和。

**部分商除以 \(n\) 的極限分布。** 令

$$
\mu_n=\frac1n\sum_{j=1}^n\delta_{a_j/n},
\qquad c_r=\frac{2\rho g_r^2}{b^2}\quad(0\le r<N),
$$

其中 \(g_r\) 表示 \(g_k\) 在剩餘類 \(r\) 的值。則 \(\mu_n\) 弱收斂到

$$
\mu=(1-\rho)\delta_0+\frac1J\sum_{r=0}^{N-1}\operatorname{Unif}[0,c_r].
$$

這裡的 \(\operatorname{Unif}[0,c_r]\) 為總質量一的均勻機率分布。證明時固定 \(k\bmod N\)。到第 \(n\) 個部分商為止，此類出現 \(n/J+O_{a,b}(1)\) 次。大部分商滿足 \(a_{j(k)+1}=2g_r^2 k/b^2+O_{a,b}(1)\)，而 \(k/n\) 在該剩餘類中形成從 \(0\) 到 \(\rho+O_{a,b}(1/n)\) 的等距網格。其餘位置除以 \(n\) 後一致趨向零，遂得所述分布。直接計數還給出

$$
\frac1n\#\{1\le j\le n:a_j>un\}
=\frac1J\sum_{r=0}^{N-1}(1-u/c_r)_++O_{a,b}(1/n),
\qquad un>2b^2,
$$

其中誤差一致於 \(u\)；最初有限個位置也吸收在誤差內。因此對任意 \(A_n\to\infty\) 且 \(A_n=o(n)\)，前 \(n\) 個部分商大於 \(A_n\) 的比例都趨向 \(\rho>0\)。又因週期內有 \(g_r=1\)，極限分布在正軸的密度第一次下降的位置是 \(2\rho/b^2\)。知道原點的質量與這個位置，便能反推既約分母 \(b\)。

**只看小數字也能測試有理和。** 對任何固定正整數 \(M\)，截頂序列 \(\min(a_j,M)\) 必為最終週期序列。理由是每輪的大部分商最終都被截成 \(M\)，而各個有界中間詞原樣循環。特別是只記錄 \(a_j=1\) 的二值序列也必最終週期，且 \(1\) 的極限頻率是有理數。對每個固定 \(M\)，連續滿足 \(a_j\le M\) 的串長還有一個固定上界，因為相鄰大部分商的索引差有界，且它們最後都超過 \(M\)。

所以只要能對實際的 \(\pi\) 證明 \(1\) 的二值序列並非最終週期，或者證明存在任意長的連續 \(1\)，都能推出 \(e+\pi\) 無理。對 \(\pi\) 前三億個部分商的統計研究實際檢查過連續 \(1\) 的長度，仍只涉及有限前綴。[探索 \(\pi\) 的連分數統計，§5、表 3](https://arxiv.org/abs/2403.16761)

現有固定指數形如 \(\lvert\pi-p/q\rvert\ge q^{-2-\varepsilon}\) 的估計，無法和上述成長律形成矛盾。反設本身就給出 \(a_{n+1}=O_{a,b}(n)\)，而上述分母成長使 \(a_{n+1}=o(q_n^\varepsilon)\) 對任意固定 \(\varepsilon>0\) 成立，正規連分數的誤差公式亦給出無理性指數 \(2\)。目前尚未把上述任一充分條件證到 \(\pi\) 身上。[固定指數結果的陳述](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex)

### 第 017 篇證明的參數門檻

第 017 篇以固定的 $\nu=2+\varepsilon>2$ 證明最終逼近下界。嘗試把 $\varepsilon$ 改成隨分母變小的量時，原證的參數條件本身給出一個門檻。以下的 $\theta,A,B,C,\eta,g$ 沿用該文第 4 節，$A$ 與本節的函數 $A(\varepsilon)$ 不同。[第 017 篇第 4 節](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/sections/conclusion.tex)

由 $B<1/C$、$B<C\theta$ 得 $A<B<\sqrt{\theta}$。令 $x=1-\sqrt{\theta}$。原證要求的正間隙滿足

$$
0<g=\nu(A(1-\eta)-\theta)-(1-\theta)
<x\bigl[\varepsilon-(1+\varepsilon)x\bigr]
\le\frac{\varepsilon^2}{4(1+\varepsilon)}.
$$

令 $w_*=\min_i\lceil\log q_i\rceil$，其中 $q_i$ 是同一輪插值採用的逼近分母。原文的權重裕度不等式左邊含正項 $\nu/w_*$，右邊至多為 $g/6$，故 $w_*>6\nu/g$，至少為 $\varepsilon^{-2}$ 量級。

若 $S=a/b$ 有理，本節前面已得到 $\log A(\varepsilon/2)=O_b(\varepsilon^{-1}\log(1/\varepsilon))$。任何滿足 $|\pi-p_i/q_i|\le q_i^{-2-\varepsilon}$ 且 $q_i\ge2$ 的分母，都嚴格違反指數 $2+\varepsilon/2$ 的下界，故 $q_i<A(\varepsilon/2)$。因此這些逼近的 $w_*$ 至多為 $O_b(\varepsilon^{-1}\log(1/\varepsilon))$。當 $\varepsilon\downarrow0$，原證要求的權重門檻與這組逼近能提供的權重範圍無法相交。

還可量化原證的維數與插值權重。由 $g>0$ 有 $x<\varepsilon/(1+\varepsilon)$ 和

$$
\nu(\sqrt{\theta}-A)
<x[\varepsilon-(1+\varepsilon)x].
$$

當 $0<\varepsilon\le1/4$ 時，$A>\theta>1/4$，故 $\log(B/A)<\varepsilon^2/2$。原證的條件 $cL>2$，配合 $L=\eta^2(B/A)^m/[2(m+1)]$、$0<\eta<1$ 與固定 $c=(\log2)/4$，給出

$$
\frac{m\varepsilon^2}{2}>\log(m+1)+\log(4/c).
$$

先得 $m$ 至少為 $\varepsilon^{-2}$ 的量級，再代回右邊便得 $m$ 至少為 $\varepsilon^{-2}\log(1/\varepsilon)$ 的量級。若採用該文第 2 節式 (2.9) 的分隔權重，取指標集合 $\{i\},\{0\}$ 得每個 $w_i>C_*v_0$。其中 $v_0=2\lfloor C^m\rfloor(\theta/B)^m\ge1$，而 $(1+\sigma)\theta<1$ 給 $\sigma<1$，所以 $C_*\ge 2m!((m+2)/\sigma)^m>(m+2)^m$。因此 $\log w_*$ 至少為 $\varepsilon^{-2}(\log(1/\varepsilon))^2$ 的量級。這是沿用明示權重選法的額外限制。[第 017 篇的完整證明，式 (2.7)–(2.9) 及第 4 節](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)

這推導的是原證參數的必要條件。實際的 $A(\varepsilon)$ 是否有足以排除 $S$ 有理的上界，仍待證。

## 九、對 $\pi$ 取倒數的 $E$ 函數判準

令 $\mathbf E$ 為 Siegel 的 $E$ 函數在代數點取值所成的環。Fischler 與 Rivoal 的命題 3.1 將 $\mathbf E$ 嵌入由整函數構成的指數多項式環。這個嵌入固定代數常數，並將數值 $e$ 送到函數 $z\mapsto\exp(z)$。[Fischler–Rivoal，命題 3.1 及緊接的註記](https://arxiv.org/pdf/2610.16603)

這給出精確交集 $\mathbf E\cap\overline{\mathbb Q}(e)=\overline{\mathbb Q}[e,e^{-1}]$。證明是將 $R(T)=A(T)/B(T)$ 約成互質的代數係數多項式。若 $R(e)\in\mathbf E$，映射 $B(e)R(e)=A(e)$ 後，有整函數 $F$ 使 $B(\exp z)F(z)=A(\exp z)$。若 $B$ 有非零根 $t$，取 $\exp z=t$ 就會得到 $A(t)=0$，與互質矛盾。因此 $B$ 只能是常數乘上 $T$ 的冪。反向由 $e,e^{-1}\in\mathbf E$ 及環的封閉性得到。

假設 $S=e+\pi$ 為代數數，則 $\overline{\mathbb Q}(e)=\overline{\mathbb Q}(\pi)$，上式化為

$$
\mathbf E\cap\overline{\mathbb Q}(\pi)
=\overline{\mathbb Q}\bigl[\pi,(S-\pi)^{-1}\bigr].
$$

這表示，在此假設下，$\pi$ 的某個代數係數有理函數值屬於 $\mathbf E$，當且僅當該有理函數的有限極點都在 $S$。特別是對每個代數數 $c$，$1/(c-\pi)\in\mathbf E$ 當且僅當 $c=S$。由於 $S>0$，證明 $1/\pi\in\mathbf E$ 就足以推出 $S$ 超越。

$1/\pi$ 已知可寫成 $G$ 函數在代數點的值。半整階 Bessel 函數或誤差函數的常見公式雖也帶有 $\pi$ 的因子，但把函數正規化為 Siegel 的 $E$ 函數時，該因子會一併移除。所查文獻未提供 $1/\pi$ 的 $E$ 函數取值表示，因此尚缺完成反證所需的那一步。[Fischler–Rivoal 的 $G$ 函數取值論文，§2.2](https://rivoal.perso.math.cnrs.fr/articles/gvalues.pdf) · [半整階 Bessel 公式](https://dlmf.nist.gov/10.16) · [誤差函數公式](https://dlmf.nist.gov/7.2)

### 代數交集與分岔判準

令 $k=\overline{\mathbb Q}$。對任意 $\mathbb Q$ 向量子空間 $V\subseteq k$，置

$$
A_V=k[\exp(\alpha):\alpha\in V],\qquad K_V=\operatorname{Frac}(A_V).
$$

令 $\operatorname{acl}(K_V)$ 表示 $\mathbb C$ 中所有在 $K_V$ 上代數的數。由 Fischler–Rivoal 的嵌入可以算出完整的交集：

$$
\operatorname{Frac}(\mathbf E)\cap\operatorname{acl}(K_V)=K_V,
\qquad
\mathbf E\cap\operatorname{acl}(K_V)=A_V.
$$

取交集左側的一個元素 $u$。將命題 3.1 的嵌入 $\Phi$ 延伸到分式域。只需考慮 $u$ 的代表及代數方程係數涉及的有限個指數相位。取這些相位張成的 $\mathbb Q$ 空間的基底 $\beta_1,\ldots,\beta_d$，使前 $m$ 個元素張成它與 $V$ 的交集。令 $H$ 清除所有相位的座標分母，寫 $Z_j=\exp(\beta_j z/H)$。不同的 Laurent 單項式具有不同指數相位，因此 $Z_1,\ldots,Z_d$ 作為函數在 $\mathbb C$ 上代數獨立。這裡用到的是相異指數函數的線性獨立性，例如在 $0$ 求導後可由 Vandermonde 行列式證明。[Fischler–Rivoal，命題 3.1 與註記 1](https://arxiv.org/pdf/2610.16603)

在這些座標裡，$\Phi(u)\in\mathbb C(Z_1,\ldots,Z_d)$，而其代數方程的係數位於 $k(Z_1,\ldots,Z_m)$。純超越擴張的相對代數閉性迫使 $\Phi(u)$ 只依賴前 $m$ 個變數。再將其寫成互質分子與分母，並用固定單項式次序把分母首係數規範為一。$\operatorname{Aut}(\mathbb C/k)$ 固定變數並作用在係數上。因代數方程只有有限個根，規範化後的各係數也只有有限軌道。若一個係數 $c$ 超越，可把它納入超越基底，再把 $c$ 依次送到 $c+j$（$j\in\mathbb Z$），並把這些自同構延伸至 $\mathbb C$，得到無窮軌道。故所有係數都在 $k$，從而 $u\in K_V$。回到 $z=1$ 時，非零的代數係數分母不會消失，因 $\beta_1/H,\ldots,\beta_m/H$ 在 $\mathbb Q$ 上獨立，Lindemann–Weierstrass 定理保證它們的指數值代數獨立。

若 $u$ 原已屬於 $\mathbf E$，$\Phi(u)$ 在全部變數裡原本是 Laurent 多項式。它既只依賴首 $m$ 個變數，便是這些變數的 Laurent 多項式。又因它固定於 $\operatorname{Aut}(\mathbb C/k)$，每個 Laurent 係數都在 $k$，所以 $u\in A_V$。兩個交集反向的包含都由 $\exp(\alpha)$ 是 $E$ 函數取值直接得到。

**套用到 $S=e+\pi$。** 若 $S=s\in k$，取 $V=\mathbb Q$，則 $s-\pi=e$。令 $w_H=(s-\pi)^{1/H}$。此時在 $k(\pi)$ 上代數的 $\mathbf E$ 元素恰為 $\bigcup_{H\ge1}k[w_H,w_H^{-1}]$。在分式域中，則是 $\bigcup_{H\ge1}k(w_H)$。因此這些代數函數的分岔只能在 $\pi=s$ 與 $\infty$。若取值已屬於 $\mathbf E$，極點也只可能在這兩處。

例如若 $u^m=P(\pi)$，其中 $m\ge2$、$P(X)\in k[X]$ 非零，而 $u\in\operatorname{Frac}(\mathbf E)$，就在某個 $H$ 下有有理函數恆等式 $U(Z)^m=P(s-Z^H)$。對 $P$ 的每個根 $c\ne s$，代換後的非零根皆保持原重數，所以該重數必為 $m$ 的倍數。反過來，若所有這些重數均為 $m$ 的倍數，提出這些 $m$ 次方因子後，只剩 $s-\pi=e$ 的有理次冪與代數常數，這時 $u$ 甚至屬於 $\mathbf E$。取 $P(X)=X$、$m=2$，因 $s>0$，根 $0$ 的重數一立即給出充分條件：

$$
\sqrt{\pi}\in\operatorname{Frac}(\mathbf E)
\quad\Longrightarrow\quad
e+\pi\text{ 超越}.
$$

這條路只需把 $\sqrt{\pi}$ 寫成兩個 $E$ 函數取值的商。半整階 Bessel 與誤差函數的標準正規化仍會約去 $\sqrt{\pi}$ 因子，目前未找到所需的商。Fischler–Rivoal 對 $\Gamma(1/2)=\sqrt{\pi}$ 的相關條件性結果處理的是 $\mathbf E$ 本身。[相關論文，命題 1](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

### 有限高斯積分值的代數獨立性

令 $K_{\exp}=k(\exp(\alpha):\alpha\in k)$，並取非零代數數 $a_1,\ldots,a_n$，使它們的平方兩兩相異。令

$$
I_i=\int_0^{a_i}e^{-t^2}\,dt,\qquad
F_i(z)=\int_0^{a_i}e^{-zt^2}\,dt
=a_i\,{}_1F_1(1/2;3/2;-a_i^2z).
$$

這些有限端點的積分不依賴所選路徑。可無條件證明 **$I_1,\ldots,I_n$ 在 $K_{\exp}$ 上代數獨立**。這裡 $F_i$ 是 $E$ 函數，且 $2zF_i'(z)+F_i(z)=a_i e^{-a_i^2z}$。[高斯積分的超幾何形式](https://dlmf.nist.gov/7.11.E4)

先證函數獨立性。將 $-a_i^2$ 與任意有限組所需的代數相位一併取有理基底後清除分母，設得到 $\nu_1,\ldots,\nu_d$。令 $X_j(w)=\exp(\nu_j w^2)$。不同單項式給出不同相位，在一般方向沿射線取 $|w|\to\infty$，可令這些相位的實部排序彼此不同。最大項支配任何有限的有理係數關係，故 $X_1,\ldots,X_d$ 在 $\mathbb C(w)$ 上代數獨立。令 $H_i(w)=wF_i(w^2)=\int_0^{a_iw}e^{-u^2}\,du$。它的導數 $a_i e^{-a_i^2w^2}$ 是 $X$ 的 Laurent 單項式乘代數常數。基域 $\mathbb C(w)(X_1,\ldots,X_d)$ 及加入 $H_i$ 後的域都可視為亞純函數域的子域，常數均為 $\mathbb C$。因此若 $H_i$ 代數相依，Ostrowski–Kolchin 定理會給出一個同基域內的有理式 $R$，其導數是各 $H_i'$ 的非零常係數線性組合。[Ostrowski–Kolchin 定理](https://arxiv.org/abs/0811.3004)

寫 $D=d/dw$。若 $DR$ 是 Laurent 多項式，則 $R$ 的每個不可約分母因子 $P$ 都須滿足 $P\mid DP$，因為不整除會使微分後的極點升一階。若 $DP=LP$，$D$ 保持各指數向量，所以 $DP$ 的 Newton 多面體包含於 $P$ 的多面體內。乘積的 Newton 多面體是兩者的和，故 $L\in\mathbb C(w)$。若 $DP=0$，同樣取 $L=0$。比較 $P$ 的兩個不同單項式，便會要求一個非零有理函數的對數導數等於 $w$ 的非零常數倍。在無窮遠，有理函數的對數導數為 $O(1/w)$，故不存在這種不可約分母。於是 $R$ 本身是 Laurent 多項式。

逐一比較相關單項式的係數，任何非零線性組合都會要求某個有理函數 $r(w)$ 滿足 $r'+2\lambda w r=c$，其中 $\lambda=-a_i^2\ne0$、$c\ne0$。有限極點會被 $r'$ 升階，故 $r$ 必為多項式。此時 $2\lambda wr$ 的最高次項無法消去，矛盾。因此 $H_i$ 在基域上代數獨立，換回 $z=w^2$ 即得 $F_i$ 在相應指數函數上代數獨立。

將 $F_i$、$e^{-a_i^2z}$ 和 $e^{\nu_jz}$ 放進同一個係數在 $k(z)$ 的線性微分系統。其唯一可能的有限奇點是 $0$，所以 Siegel–Shidlovskii 定理可在 $z=1$ 使用。它把函數的超越次數傳到該點，而指數值 $e^{\nu_j}$ 由 Lindemann–Weierstrass 定理代數獨立。由於每條數值關係只涉及有限個相位，結論擴及整個 $K_{\exp}$。[Siegel–Shidlovskii 定理及 Beukers 的精化](https://arxiv.org/abs/math/0405549)

因此 $\operatorname{erf}(a_i)/\operatorname{erf}(a_1)=I_i/I_1$（$i=2,\ldots,n$）在 $K_{\exp}$ 上代數獨立。特別地，至多有一組 $\{a,-a\}$，其中 $a$ 為非零代數數，能使 $\operatorname{erf}(a)$ 在 $K_{\exp}$ 上代數。若 $a$ 不在實軸或虛軸，$\bar a^2\ne a^2$，且 $K_{\exp}$ 在複共軛下穩定，故 $\operatorname{erf}(a)$ 與 $\operatorname{erf}(\bar a)$ 若其中之一代數於 $K_{\exp}$，另一個也會如此，與比值結論矛盾。因此 **實軸與虛軸之外的代數點，其 $\operatorname{erf}$ 值必超越於 $K_{\exp}$**。若在任一非零代數點證得 $\operatorname{erf}(a)$ 代數於 $K_{\exp}$，則由 $I_a$ 的獨立性及 $I_a=\sqrt\pi\,\operatorname{erf}(a)/2$，即可推出 $\sqrt\pi$ 超越於 $K_{\exp}$，進而推出 $e+\pi$ 超越。這樣的點目前還沒有找到。[誤差函數的正規化](https://dlmf.nist.gov/7.11.E4)

半整階 Bessel 的直接公式也可沿同一路線檢查。$J_{\pm1/2}(z)$ 為 $\sqrt{2/(\pi z)}$ 乘以正弦或餘弦，再用階數遞推，其他半整階值仍只有這個共同因子、三角函數及有理函數。Siegel 正規化的 Gamma 因子約去 $\sqrt\pi$，所得在非零代數點的取值落在 $K_{\exp}$。所以改用這族正規化的 Bessel 值並未增加可供構造 $\sqrt\pi$ 商表示的生成元。[半整階 Bessel 公式](https://dlmf.nist.gov/10.16) · [階數遞推](https://dlmf.nist.gov/10.6)

### 正規化高斯值的關係結構

令 $K=K_{\exp}$、$c=\sqrt{\pi}/2$。對每個非零代數數 $b$ 選一個平方根 $a_b$，令 $I_b=\int_0^{a_b}e^{-t^2}\,dt$，以及 $Y_b=\operatorname{erf}(a_b)=I_b/c$。更換平方根只改變相應數值的符號。上一小節已證出整族 $I_b$ 在 $K$ 上代數獨立。由此可以限制整族 $Y_b$ 之間的所有關係。

取任意非空有限集 $J$ 和 $b_0\in J$。$Y_b/Y_{b_0}=I_b/I_{b_0}$（$b\in J\setminus\{b_0\}$）代數獨立，故 $K(Y_b:b\in J)$ 的超越次數至少為 $|J|-1$。因此在多項式環 $K[X_b:b\in J]$ 中的關係理想至多為高度一的素理想。若有非零關係，取一個最小的相依指標集 $J_0$，則該理想由一個不可約多項式 $P$ 生成。把變數增加到任意包含 $J_0$ 的有限集時，$P$ 仍不可約，關係理想仍至多高度一，所以仍由 $P$ 生成。這也證明 $J_0$ 唯一，整個無窮族的關係理想仍由同一個 $P$ 生成。

$P$ 必為非齊次，因為齊次關係代入 $Y_b=I_b/c$ 後會直接成為 $I_b$ 的關係。複共軛只會置換 $b$ 與 $\bar b$，並可能改變所選平方根的符號。因此，若唯一最小集 $J_0$ 存在，它必在複共軛下保持不變。

**任何一條這類數值關係都足以證明 $e+\pi$ 超越。** 若 $c$ 在 $K$ 上代數，則 $I_b$ 在代數擴張 $K(c)$ 上仍獨立，除以非零的 $c$ 不會產生關係。故存在關係便迫使 $c$ 和 $\pi$ 都超越於 $K$，而 $e$ 已在 $K$ 中。這把上一小節只尋找單一代數值的判準，擴大到任意有限個不同平方的代數端點之間的多項式關係。相反地，若讓端點一併按比例變動，函數 $\operatorname{erf}(a_b\sqrt z)$ 已由上一小節的函數獨立性證出在 $\mathbb C(z)$ 上代數獨立。一個能完成原題的關係必須依靠特殊點的取值。

也可精確檢查兩組積分表示是否真的提供不同資料。對任意有限端點集 $A,B$，令 $K_A=K(I_b:b\in A)$，則在 $\mathbb C$ 中

$$
\operatorname{acl}(K_A)\cap\operatorname{acl}(K_B)
=\operatorname{acl}(K_{A\cap B}),\qquad
K_A\cap K_B=K_{A\cap B}.
$$

為證第一式，把共同變數加進底域，並視其餘兩組為互不相交。若某共同元素 $u$ 在底域上超越，而分別在兩組的生成域上代數，加入 $u$ 後，兩組相對於新底域的超越次數各少一。兩組的聯集由 $I_b$ 的獨立性只少一，卻至多是兩個相對超越次數的和，矛盾。第二式再用純超越擴張的相對代數閉性。特別地，若 $\sqrt\pi$ 能從兩組互不相交的有限端點各自作代數表示，它就必代數於 $K$。若兩個表示均為有理式，它就必在 $K$ 內。

若關係 $P$ 存在，按齊次次數拆解 $P(I_b/c)=0$ 並清除 $c$ 的分母，即知 $c$ 代數於 $K_{J_0}$。各非零齊次成分在 $I_b$ 上不消失，故所得方程確實非零。反過來，任何使 $c$ 代數於 $K_A$ 的有限集 $A$ 都須包含 $J_0$。否則 $I_b$（$b\in J_0\setminus A$）在 $K_A(c)$ 上獨立，除以 $c$ 後仍獨立。將 $P$ 視為這些變數的多項式，其非零係數只依賴 $J_0\cap A$ 中的 $Y_b$，而這個真子集代數獨立，故係數不會全消失，矛盾。到目前為止，仍未找到所需的數值多項式關係。

### 高斯尾積分的函數域與數值域

取正實代數數 $a$，令 $b=a^2$。在 $\Re z>0$ 上定義

$$
I_a(z)=\int_0^a e^{-zu^2}\,du,\qquad
d_a(z)=\int_0^\infty e^{-zt}(1+t/b)^{-1/2}\,dt.
$$

$I_a$ 是前文的有限端點 $E$ 函數。用 $t=u^2-b$ 換元，再套用完整的高斯積分，得到

$$
d_a(z)=a e^{bz}\left(\frac{\sqrt\pi}{\sqrt z}-2I_a(z)\right).
$$

$\sqrt z$ 取右半平面上與正實軸相容的分支。Borel 核 $(1+t/b)^{-1/2}$ 在正實射線上解析，與 $\sum_{n\ge0}(-1)^n(1/2)_n/(b^n z^{n+1})$ 的 Borel 變換相符。該形式級數屬於算術 Gevrey 的 $\mathit{Э}$ 函數類，因此 $d_a(1)$ 是 $\mathbf D$ 的元素，兩個側向慣例在這個方向給出同一值。[Fischler–Rivoal，§2.2 與推論 1 的證明](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf) · [不完全 Gamma 函數的半整階公式](https://dlmf.nist.gov/8.4.E6)

**函數域。** 令 $K_{\mathrm{fun}}$ 為 $k=\overline{\mathbb Q}$ 上由 $z$ 與所有 $E$ 函數生成的域。把函數在 $0$ 展開，即可將它嵌入 $k((z))$。假如一個複常數 $c$ 滿足係數在 $K_{\mathrm{fun}}$ 的非零多項式，取所有係數 Laurent 級數中的最低次數。這一階的係數給出一條在 $c$ 消失的非零 $k$ 多項式。由於 $k$ 代數閉，必有 $c\in k$。現在

$$
z\left(\frac{d_a(z)}{a e^{bz}}+2I_a(z)\right)^2=\pi.
$$

$\pi$ 是超越常數，所以 $d_a(z)$ 必超越於 $K_{\mathrm{fun}}$。此外 $z\,d_a'(z)=(bz-\tfrac12)d_a(z)-b$，並且 $2z\,I_a'(z)=a e^{-bz}-I_a(z)$，故可把 $1,e^{bz},e^{-bz},I_a,d_a$ 放進同一個線性微分系統。此系統在 $z=1$ 是普通點。

**數值域。** 令 $F=\operatorname{Frac}(\mathbf E)$。在 $z=1$ 代入恆等式，可得 $F(d_a(1))=F(\sqrt\pi)$。如果 $S=e+\pi=s\in k$，則 $\pi=s-e\in F$，且前文的代數交集結果在這個假設下給出 $\sqrt\pi\notin F$。因此 $d_a(1)$ 在 $F$ 上的次數恰為二，最小多項式為

$$
\bigl(X+2a e^b I_a(1)\bigr)^2-a^2 e^{2b}(s-e).
$$

另一根為 $-a e^b(\sqrt\pi+2I_a(1))$。所假設的二次擴張對應到曲線 $v^2=s-T$ 在 $T=e$ 的取值。把先前的 $\mathbf E$ 嵌入延伸至 $F$，便有 $T=e\mapsto e^z$。若進一步用單值亞純函數表示 $v$，就需要 $v^2=s-e^z$，而右側的零點都是單零點，所以這種延伸不存在。要由此推出矛盾，還需證明這個嵌入有理由包含 $d_a(1)$。

只要證明任一個正代數 $a$ 的 $d_a(1)$ 在 $F$ 上的次數異於二，就能推出 $e+\pi$ 超越。上面的函數域結論尚無適用的專門化定理可以傳到這個數值。完整系統在 $1$ 是普通點，但其中的 $d_a$ 來自發散級數的 Borel 和，而 $E$ 函數的專門化定理要求 $E$ 函數。Fischler–Rivoal 給出的混合提升結果有猜想前提，且其直接形式處理線性關係。此處還需要排除上述特定的二次關係。[Fischler–Rivoal，猜想 3 與定理 4](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

### 高斯二次關係的混合項無法按函數拆開

沿用 $b=a^2$，設 $B(z)=e^{bz}I_a(z)$ 及 $J(z)=zB(z)d_a(z)$。上節的平方恆等式給出

$$
J(z)=\frac{a\pi}{4}e^{2bz}-a zB(z)^2-\frac{z\,d_a(z)^2}{4a}.
$$

後兩項分別是一個 $E$ 函數與一個算術 $\mathit{Э}$ 函數的 Borel 和。對最後一項，令 $h(t)=(1+t/b)^{-1/2}$。將卷積中的變數平移 $t/2$ 後積分，可得

$$
(h*h)(t)=2b\arcsin\frac{t}{2b+t},\qquad
(h*h)'(t)=\frac{2b^{3/2}}{(2b+t)\sqrt{b+t}}.
$$

$d_a^2$ 的 Laplace 核是 $h*h$。它在 $0$ 消失，所以由分部積分，$z\,d_a^2$ 的核正是 $(h*h)'$，為正實射線上無奇點的代數函數。由 $B$ 和 $d_a$ 的一階方程還可求得

$$
J'(z)-2bJ(z)=\frac a2\,d_a(z)-bB(z).
$$

**整函數限制。** 考慮一個混合函數 $H=E+g$，其中 $E$ 是 $E$ 函數，$g$ 是算術 $\mathit{Э}$ 級數的 Borel 和。固定側向慣例後，涉及的有限個級數可取同一個足夠靠近正實軸的非奇異方向。若 $H$ 延拓為指數型整函數，則 $g=H-E$ 也如此。由 Borel 和的漸近估計，$g$ 在一個張角大於 $\pi$ 的閉扇形上有界。補扇形的張角小於 $\pi$，而指數型的增長階至多為一。Phragmén–Lindelöf 原理使 $g$ 在補扇形也有界，故由 Liouville 定理為常數。在 Borel 和的漸近展開中讀取常數項，可知這個常數是代數數。於是 $H$ 本身是 $E$ 函數。[Fischler–Rivoal，§2.1 對混合函數的定義及引理 1](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

由此可精確找出一階方程的哪個解可寫成混合函數。對 $c\in\mathbb C$，若 $J(z)-c e^{2bz}$ 可以寫成 $E$ 函數加 Borel 和，把已知的兩項移到另一側，就得到同類表示

$$
\left(\frac{a\pi}{4}-c\right)e^{2bz}=E(z)+g(z).
$$

左側是指數型整函數，故由上述限制，它的常數 Taylor 係數必為代數數。反過來，若 $\frac{a\pi}{4}-c$ 是代數數，便可直接把對應的指數函數加進 $E$ 部分。因此 $J-c e^{2bz}$ 可寫成混合函數的充要條件是 $c\in\frac{a\pi}{4}+k$。特別地，$J$ 本身無法寫成混合函數。

**回到取值。** 恆等式給出 $J(1)\in\mathbf E+\mathbf D$ 等價於 $\pi e^{2b}\in\mathbf E+\mathbf D$。若 $e+\pi=s\in k$，則 $\pi e^{2b}=s e^{2b}-e^{2b+1}\in\mathbf E$，因而上述取值必有加法分解。例如取 $a=1/\sqrt2$，就只需排除

$$
J(1)=e^{1/2}I_{1/\sqrt2}(1)d_{1/\sqrt2}(1)\in\mathbf E+\mathbf D.
$$

這把前一個二次關係改寫為具體點值的加法分解問題。上面的函數限制已排除整段恆等式，單點仍需另外處理。即使使用混合函數的線性提升，亦須先符合其混合函數假設，而這裡已證出 $J$ 不符合。

### 取值與除以 $z-1$ 的差別

固定靠近正實軸的上側慣例。令 $\mathcal R$ 為 $k$ 上由全部 $E$ 函數及同側算術 $\mathit{Э}$ 級數的 Borel 和生成的函數環。每一個有限表達式都可取共同的非奇異小正方向，所得函數沿同一分支延拓到 $z=1$。對 $E$ 函數使用廣義 Gevrey 展開，對純 Borel 和只用指數相位 $0$，遂得任意 $f\in\mathcal R$ 的有限分解

$$
f(z)=\sum_{\rho\in k} e^{\rho z} f_\rho(z).
$$

每個 $f_\rho$ 在 $z=1$ 正則。對生成元，這是因為相位分量及純 Borel 和都來自有限奇點只可能在 $0$ 的 $E$ 算子。對有限和與乘積，沿同一分支取值即可保留正則性。廣義 Gevrey 展開的唯一性保證不同表示給出同一組分量。方向取得足夠靠近正實軸時，生成元的分量都穩定，所以所得分解亦與共同小方向的選擇無關。[Fischler–Rivoal 2026，定義 2.1、引理 2.2、定理 2.3 與命題 3.1 的證明](https://arxiv.org/pdf/2610.16603) · [Fischler–Rivoal 2024，§2.1](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

定義

$$
\Psi(f)(w)=\sum_{\rho\in k} e^{\rho w} f_\rho(1).
$$

相乘時，相位相加並對係數作卷積，所以 $\Psi$ 是環同態。它滿足 $\Psi(f)(1)=f(1)$ 及 $\Psi(z-1)=0$，因此可降至商環 $\mathcal R/(z-1)\mathcal R$。在 $E$ 函數上，這正是先取值再套用前文的 Fischler–Rivoal 嵌入。任何 $f\in(z-1)\mathcal R$ 的每個相位係數都必在 $1$ 消失，因為不同指數函數線性獨立。[Fischler–Rivoal 2026，命題 3.1](https://arxiv.org/pdf/2610.16603)

高斯恆等式給出兩個明確元素

$$
U(z)=\frac{d_a(z)}{a e^{bz}}+2I_a(z)=\frac{\sqrt\pi}{\sqrt z}
\in\mathcal R,\qquad \pi=z\,U(z)^2\in\mathcal R.
$$

$U$ 只有相位 $0$，所以 $\Psi(U)=\sqrt\pi$，而 $\Psi(e^z)=e^w$。因此 **$[U]$ 與 $[e^z]$ 在商環 $\mathcal R/(z-1)\mathcal R$ 中代數獨立**。若它們滿足代數係數多項式關係 $P([U],[e^z])=0$，套用 $\Psi$ 得 $P(\sqrt\pi,e^w)=0$。先按不同指數相位比較係數，再用 $\pi$ 超越，便知 $P$ 必為零多項式。同理，$[\pi]$ 與 $[e^z]$ 也是代數獨立的。這裡的商環仍保有不同相位在 $1$ 的各自取值。

**對原題的限制。** 假設 $S=e+\pi=s\in k$，則 $e^z+\pi-s$ 在 $1$ 消失，卻在上述商環裡仍非零。故

$$
\frac{e^z+\pi-s}{z-1}\notin\mathcal R.
$$

反設下，商式在 $1$ 的奇點可去，整除障礙來自個別指數相位。例如相位 $1$ 的分量係數為 $1$。這把缺口定位成由商環到數值環的取值同態。即使容許所有 $E$ 函數與同側算術 Borel 和的有限乘積，仍需一個能把這條特定點值關係提升為環內整除的結果。只對加法混合函數成立的提升假設尚不足以套用在這個乘積環上。[Fischler–Rivoal 2024，猜想 3 與定理 4](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

也可以同時保留任意多個指數相位。若 $\alpha_1=1,\ldots,\alpha_m\in k$ 在 $\mathbb Q$ 上線性獨立，則 $[\pi],[e^{\alpha_1z}],\ldots,[e^{\alpha_mz}]$ 在上述商環上仍代數獨立，因為不同指數單項式的相位互異。若 $S=s\in k$，則這個多項式子環的數值取值理想恰由 $Y+X_1-s$ 生成，其中 $Y$ 代表 $[\pi]$，$X_j$ 代表 $[e^{\alpha_j z}]$。把 $Y$ 換成 $s-X_1$ 後，沒有其他關係，因為 Lindemann–Weierstrass 定理使互異相位的指數值在 $k$ 上線性獨立。

### 明示的 $E$ 函數逼近及其有限點限制

取已知的正係數級數

$$
\frac1\pi=\sum_{n=0}^{\infty}c_n,\qquad
c_n=\frac{(42n+5)\binom{2n}{n}^3}{2^{12n+4}},\qquad
s_n=\sum_{j=0}^nc_j .
$$

若 $G(z)=\sum c_nz^n$，則 $G$ 是 $G$ 函數，且 $\sum s_nz^n=G(z)/(1-z)$ 亦然。把係數除以 $n!$ 再乘上 $\exp(-z)$，得到明示的 $E$ 函數

$$
F(z)=\exp(-z)\sum_{n=0}^{\infty}s_n\frac{z^n}{n!}.
$$

對實數 $x\ge0$，$F(x)$ 是 $s_n$ 的 Poisson 加權平均，故 $F(x)<1/\pi$，而 $F'(x)=\exp(-x)\sum c_{n+1}x^n/n!>0$。相鄰 $c_n$ 的比值趨近 $1/64$，故尾差 $d_n=1/\pi-s_n$ 的 $n$ 次根也趨近 $1/64$。取任意 $0<\eta<1/64$，以常數倍的 $(1/64-\eta)^n$ 與 $(1/64+\eta)^n$ 夾住 $d_n$，代回 Poisson 加權公式，即得

$$
\lim_{x\to+\infty}-\frac{\log(1/\pi-F(x))}{x}=\frac{63}{64}.
$$

此構造量化了逼近速度。Fischler–Rivoal 的一般定理已證明 $G$ 值可以是 $E$ 函數在無窮遠的極限。[級數來源，§2.2](https://rivoal.perso.math.cnrs.fr/articles/gvalues.pdf#page=7) · [無窮遠極限定理](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

也可以從 Gauss 求和公式出發，在同一構造裡取 $c_n=\tfrac14(1/2)_n^2/((2)_n n!)$，得到另一個 $E$ 函數 $H$。由 Beta 積分公式，這組 $c_n$ 等於 $\tfrac14\mathbb E[T^n]$，其中 $T$ 是兩個獨立 Beta 隨機變數的乘積，參數分別為 $(1/2,3/2)$ 和 $(1/2,1/2)$。把幾何級數的尾差代入 Poisson 加權公式，得到

$$
\frac1\pi-H(z)=\frac14\mathbb E\left[\frac{T}{1-T}\exp\bigl(-(1-T)z\bigr)\right].
$$

對 $z=x+iy$ 且 $|y|\le\pi$，將右側乘上 $\exp(iy/2)$，其實部嚴格為正，因為 $0<T<1$ 給出 $\cos(y(T-1/2))>0$。所以這個 $H$ 在整個帶狀區域 $|\operatorname{Im}z|\le\pi$ 內都不取 $1/\pi$，包括每個有限實點。這兩個候選給出了無窮遠的極限，至今尚未給出反證需要的有限代數點取值。[Gauss 求和公式](https://dlmf.nist.gov/15.4.E20) · [Beta 積分公式](https://dlmf.nist.gov/5.12.E1)

### 有限複數解的數量

上一小節的 Gauss 構造其實確定能在有限複數點達到 $1/\pi$。令 $W(z)=1/\pi-H(z)$。將 $u=1-T$ 並把權重 $T/[4(1-T)]$ 吸收進測度，可寫為

$$
W(z)=\int_0^1 e^{-uz}\,d\nu(u).
$$

$\nu$ 是有限正測度。因為兩個 Beta 變數的密度在 $(0,1)$ 都嚴格為正，$\nu$ 對區間 $(0,1)$ 內的每個非空開子區間亦給出正測度。令 $B(w)=\exp(iw/2)W(iw)$，其零點是 $W$ 的零點旋轉 $-\pi/2$ 後所得，重數保持。由積分表示得

$$
B(w)=\int_0^1\exp\bigl(i(1/2-u)w\bigr)\,d\nu(u),
\qquad |B(w)|\le\nu([0,1])e^{|\operatorname{Im}w|/2}.
$$

所以 $B$ 是指數型整函數，且在實軸有界，故屬於 Cartwright 類。沿 $w=\pm iy$（$y>0$），積分全為正。任給 $\delta>0$，端點附近具正測度的區間給出常數倍 $e^{(1/2-\delta)y}$ 的下界，因而 $\log|B(\pm iy)|/y\to1/2$。Cartwright–Levinson 定理給出左右半平面各自的零點數皆漸近於 $R/(2\pi)$。旋轉回去可知，**在 $|z|\le R$ 中，$H(z)=1/\pi$ 的解數（計重數）漸近於 $R/\pi$。** [Kusis 所證的 Cartwright–Levinson 定理](https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=4758&wshow=paper)

若這些解有任一個是代數數，作為 $E$ 函數值的 $1/\pi$ 就會滿足第九節的超越性判準。等價地，若 $e+\pi$ 是代數數，這無窮多個解必須全部是超越數。零點計數給出有限複數解的存在與數量，但目前沒有證明其中有代數點。

### Gauss 構造的所有解都是超越數

對這個 $H$，可以無條件排除所有有限代數點。令 $G(t)=\tfrac14\,{}_2F_1(\tfrac12,\tfrac12;2;t)$。寫 $H(z)=\sum h_nz^n/n!$，則將指數生成函數的係數改為普通生成函數，得到

$$
\sum_{n\ge0}h_nt^n
=\frac1{1+t}\sum_{j\ge0}s_j\!\left(\frac{t}{1+t}\right)^j
=G\!\left(\frac{t}{1+t}\right).
$$

第一個等號來自 $h_n=\sum_{j=0}^n(-1)^{n-j}\binom nj s_j$ 的二項轉換，第二個來自 $\sum s_jt^j=G(t)/(1-t)$。$G$ 的 Gauss 微分方程的奇點只可能在 $0,1,\infty$。在 $t\mapsto t/(1+t)$ 下，這三個點的原像分別是 $0,\infty,-1$，所以 $H$ 所對應的普通生成函數只有一個可能的非零有限奇點 $-1$。[Gauss 微分方程](https://dlmf.nist.gov/15.10)

Delaygue 的定理指出，若同一個 $E$ 函數在兩個非零代數點 $\alpha,\beta$ 取得相同的超越值，則 $\alpha/\beta$ 必等於其普通生成函數的兩個非零有限奇點之比。在這裡該比只能是 $1$。[Delaygue 的定理](https://arxiv.org/abs/2210.12046) · [Fischler–Rivoal 的敘述，命題 1](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/logE.pdf)

若某個代數數 $\alpha$ 使 $H(\alpha)=1/\pi$，由 $H(0)=1/4$ 知 $\alpha\ne0$。因 $H$ 的係數有理且 $1/\pi$ 為實超越數，$\bar\alpha$ 也給出同一個值。上述定理迫使 $\alpha/\bar\alpha=1$，即 $\alpha$ 為實數。這與前面證明的實軸上 $H(x)<1/\pi$ 矛盾。因此，**上一節按 $R/\pi$ 的漸近式計出的那批解，全都是超越數。** 這項排除針對特定的 Gauss 構造。要完成 $e+\pi$ 的判準，仍需找到其他構造的有限代數點取值，或另證足以排除有理關係的結果。

### Ramanujan 構造有一個已隔離的負實解

回到以 Ramanujan 級數構造的 $F$。若 $G(t)=\sum_{n\ge0}c_nt^n$，則

$$
G(t)=\frac{42\theta+5}{16}\,{}_3F_2(1/2,1/2,1/2;1,1;t/64),
\qquad \theta=t\frac{d}{dt}.
$$

其超幾何方程只有 $0,64,\infty$ 三處可能的奇點，施加 $42\theta+5$ 不會新增奇點。和 Gauss 構造一樣，$F$ 所對應的普通生成函數為 $G(t/(1+t))$。所以非零有限奇點只可能是 $-1,-64/63$。Delaygue 定理現給出：若兩個非零代數點取到同一個超越值，兩點之比必在 $\{1,63/64,64/63\}$。特別是，若代數點 $\alpha$ 滿足 $F(\alpha)=1/\pi$，其共軛也取到同一值。由於 $\alpha/\bar\alpha$ 的模長為 $1$，唯一可能的比值是 $1$，故 $\alpha$ 必為實數。再由 $F(x)<1/\pi$ 對 $x\ge0$ 成立，所有代數候選都必在負實軸。不同的代數解最多兩個，否則最小與最大絕對值之比將超出允許的範圍。[Delaygue 定理](https://arxiv.org/abs/2210.12046)

對 $x\ge0$，寫 $d_n=1/\pi-s_n$，則

$$
J(x)=e^{-x}\bigl(1/\pi-F(-x)\bigr)
=\sum_{n=0}^{\infty}d_n\frac{(-x)^n}{n!}.
$$

以兩套有理區間計算得到 $J(850)>0>J(851)$。其中一套以 $c_{n+1}/c_n<1/32$（$n\ge1$）控制尾和。用 $d_n$ 的第 $400$ 項截斷下界與 $c_{400}/31$ 的尾和上界，再用第 $160,161$ 項交錯截斷，得到 $J(850)\in(3.70764715,3.70764716)\times10^{-8}$、$J(851)\in(-1.46276328,-1.46276327)\times10^{-8}$。

同法計算 $J^{(k+1)}(850)=(-1)^{k+1}\sum d_{n+k+1}(-850)^n/n!$（$0\le k<12$）。以這些區間展開 $J'(850+y)$（$0\le y\le1$），其餘項至多為 $10^{12}\sum_{k\ge12}32^{-k}/k!<10^{-13}$，因 $d_{k+1}\le32^{-k}$ 且 $e^{850/32}<10^{12}$。計得 $J'(x)<-5.15\times10^{-8}$ 於整段 $[850,851]$，故該段的根唯一。另一套整數計算將其隔離在 $(14272656296/16777216,14272656297/16777216)$。所以 $F(z)=1/\pi$ 在 $(-851,-850)$ 有唯一實解，約為 $-850.71660855$。目前尚未判定該根的代數性。若能證明這個根是代數數，即可由第九節的判準證明 $e+\pi$ 超越。

### 負實解在整條實軸上的唯一性

對 Ramanujan 構造，可把上節的區間唯一性加強成整條實軸的唯一性。令 $T=X_1X_2X_3/64$，其中 $X_i$ 是獨立的 Beta$(1/2,1/2)$ 隨機變數。由 Beta 矩公式，$c_n=(42n+5)\mathbb E[T^n]/16$。令 $h(s)=(1-e^{-s})^{-1/2}$、$K=h*h*h$，這裡的卷積在正半軸上進行。由 $-\log X_i$ 的密度 $e^{-s/2}h(s)/\pi$ 可得 $T$ 的密度

$$
\rho(t)=\frac{8}{\pi^3}t^{-1/2}K(s),
\qquad s=\log\frac1{64t},\quad 0<t<1/64.
$$

設 $w(t)=t\rho(t)/[16(1-t)]$。把幾何級數尾和代入 $J(x)$ 的定義，得到

$$
J(x)=\int_0^{1/64}w(t)e^{-xt}
\left(47+\frac{42t}{1-t}-42xt\right)\,dt
=\int_0^{1/64}w(t)e^{-xt}\left(42\frac{K'(s)}{K(s)}-16\right)\,dt .
$$

第二式對 $-42xt e^{-xt}$ 分部積分。端點項消失，因 $tw(t)$ 在兩端都趨於零。下文的單純形積分給出 $K(s)=O(\sqrt{s})$ 在 $s\downarrow0$ 成立，且 $K(s)=O(s^2)$ 在 $s\to\infty$ 成立。結合 $sK'(s)/K(s)$ 有界，可知分部積分後的被積函數仍可積。[Beta 積分與矩公式](https://dlmf.nist.gov/5.12)

為了確定最後一個因子的符號，令 $g(s)=\sqrt{s/(1-e^{-s})}$ 且 $r(s)=s(\log g)'(s)$。直接微分可知 $(\log g)''(s)<0$，而 $r(s)=\tfrac12(1-s/(e^s-1))$ 遞增，介於 $0$ 與 $1/2$。把卷積變數縮放到單純形 $u_1+u_2+u_3=1$，可得 $K(s)=s^{1/2}$ 乘上 $\prod_i u_i^{-1/2}g(su_i)$ 的積分。以此被積函數歸一化為測度，令 $R=\sum_i r(su_i)$。由 $r(s)/s$ 遞減以及 $r$ 遞增，得 $r(s)\le R\le3r(s)$。因此 $\operatorname{Var}(R)\le1/4$，而微分給出

$$
s(\log K)'=\tfrac12+\mathbb E R,\qquad
s^2(\log K)''
=-\tfrac12+\mathbb E\!\sum_i(su_i)^2(\log g)''(su_i)+\operatorname{Var}(R)<0 .
$$

第一式給出 $1/2\le sK'/K\le2$，第二式給出 $K'/K$ 嚴格遞減。因此 $K'/K$ 隨 $s$ 由 $0$ 增至無窮大而從無窮大減至 $0$。換回 $t$，有唯一 $t_0\in(0,1/64)$ 使積分中的帶符號密度在 $t<t_0$ 為負，在 $t>t_0$ 為正。對 $e^{xt_0}J(x)$ 求導後，兩側的被積函數都嚴格為負，因原密度再乘上 $t_0-t$。所以 $e^{xt_0}J(x)$ 在整條實軸嚴格遞減。它在 $x=0$ 為正，且 $x\to+\infty$ 時，低於 $t_0$ 的一段負質量指數增長，正部分則有界，故整體趨於負無窮。這直接證出唯一的實根，先前的證書負責定位。

結合 Delaygue 定理排除非實代數點，**在所有 $F(z)=1/\pi$ 的解中，唯一可能為代數數的是 $z_* \approx -850.71660855$。** 目前未證出 $z_*$ 為代數數或超越數。

### 對唯一候選的有限代數性檢驗

令 $x_*=-z_*>0$。用 $J$ 的交錯級數和以 $850$ 為中心的 Taylor 區間估計二分定位，再以原交錯級數獨立核對兩端異號，得到

$$
\frac{u}{2^{430}}<x_*<\frac{u+1}{2^{430}},
\qquad
u=2358756158840092399832127972420665392058952310239399631739881326572066011459845786604545052061448614400567016983274493057612962402367.
$$

精確取整顯示，對 $j=0,\ldots,7$，兩端的 $10^{105}x^j$ 都有相同的下取整，記為 $m_j$。取整格基底 $(\mathbf e_j,m_j)$，其中 $\mathbf e_j$ 是八維標準基底。若有非零 $P(X)=\sum_{j=0}^7 a_j X^j\in\mathbb Z[X]$ 滿足 $P(x_*)=0$ 且 $|a_j|\le10^{14}$，則格向量 $(a_0,\ldots,a_7,\sum a_jm_j)$ 的最後一個座標絕對值至多為 $8\cdot10^{14}$，因每項的取整誤差小於一。故其長度平方至多 $72\cdot10^{28}$。

用 LLL 的整數換行取得另一組基底，再獨立以有理數高斯消去核對換行矩陣的行列式為 $1$、以有理 Gram–Schmidt 重算正交長度。最小的正交長度平方取整後為 $13656659235868786829033637574021$，大於 $72\cdot10^{28}$。每個非零格向量在其最後非零基底係數對應的正交方向上，投影長度至少是該正交長度。兩個界相衝突。因此，**$z_*$ 不可能滿足任意次數至多 $7$、係數絕對值都不超過 $10^{14}$ 的非零整係數多項式。** 這仍是有限範圍的排除，根的代數性與原題仍未決定。[LLL 原論文](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf)

## 十、正項級數直接相加的分母障礙

考慮兩個正項級數的部分和。由 $0\le2t(1-t)\le1/2$ 可逐項積分，而 $u=2t-1$ 將左側化為 $\int_{-1}^1du/(1+u^2)$。由此得到

$$
\frac{\pi}{2}=\int_0^1\frac{dt}{1-2t(1-t)}
=\sum_{j=0}^\infty c_j,\qquad
c_j=\frac{2^j(j!)^2}{(2j+1)!}
=\frac{2^j}{(2j+1)\binom{2j}{j}} .
$$

令 $R_n=\sum_{k=0}^n1/k!+2\sum_{j=0}^n c_j$，並令 $q_n$ 為其既約分母。雖然 $R_n$ 嚴格由下逼近 $S$，它的正規化誤差反而滿足 $q_n(S-R_n)\to+\infty$。

令 $A_n=n!\sum_{k=0}^n1/k!$。因 $A_n=nA_{n-1}+1$ 且 $A_0=1$，模質數 $p$ 時每到 $p$ 的倍數便重設為 $1$，所以 $A_n\equiv A_{n\bmod p}\pmod p$。模 $3$ 的餘數為 $(1,2,2)$，模 $7$ 的餘數為 $(1,2,5,2,2,4,4)$。兩組都沒有零，故 $e$ 的部分和在 $p=3,7$ 的估值恰為 $-v_p(n!)$。

另一方面，對 $p=3,7$，Legendre 階乘公式給出 $v_p\binom{2j}{j}\le\lfloor\log_p(2j+1)\rfloor$。加上 $v_p(2j+1)$，可知每個 $c_j$（$0\le j\le n$）在 $p$ 的估值至少為 $-2\log_p(2n+1)$，部分和也滿足同一個界。對充分大的 $n$，$e$ 的部分和在 $p=3,7$ 估值都嚴格較小，相加不會消去其分母中的相應質因數。因此

$$
q_n\ge 3^{v_3(n!)}7^{v_7(n!)}
\ge \frac{(\sqrt3\,7^{1/6})^n}{(n+1)^C}
$$

對某個固定 $C>0$ 成立。又由 $\binom{2n+2}{n+1}\le4^{n+1}$ 得 $S-R_n\ge2c_{n+1}\ge2^{-n}/(2n+3)$。因 $\sqrt3\,7^{1/6}>2$，兩式相乘即證所述發散。這項障礙用的是實際既約分母。它排除了這一族同時截斷方式作為非零整係數線性式趨零的來源，尚未排除其他截斷方式或更一般的混合逼近。

同一估計適用於不同的截斷位置。若 $e$ 截到 $m$、$\pi$ 截到 $n$，且 $m\ge c n$，其中 $c>\log 2/\log(\sqrt3\,7^{1/6})$ 固定，則這兩個質因數的分母貢獻至少為 $(\sqrt3\,7^{1/6})^m/(m+1)^C$。它與 $\pi$ 尾項下界相乘後仍趨向無窮。因而只縮短一小部分的 $e$ 截斷，仍無法解決這個分母問題。

### 分開截斷後，大質數仍造成密度一的障礙

這裡令 $R_{m,n}=\sum_{k=0}^m1/k!+2\sum_{j=0}^n c_j$，$q_{m,n}$ 為既約分母。先取 $m\le n$。對質數 $n<p\le2n+1$，令 $r=(p-1)/2$、$s=n-r$，則 $0\le s\le r$。由於 $m<p$，$e$ 的部分和在乘上 $p$ 後模 $p$ 為零。對 $j<r$，$pc_j$ 模 $p$ 也為零。若 $j=r+k$，則分母中只有一個 $p$，由 Wilson 定理及 $r+h\equiv h-1/2\pmod p$ 得

$$
pR_{m,n}\equiv -2^{r+1}(r!)^2 B_s\pmod p,
\qquad B_s=\sum_{k=0}^s\frac{\binom{2k}{k}}{8^k}.
$$

因此 $p$ 被約掉，恰好等價於 $B_s\equiv0\pmod p$。例如 $n=100$ 時，$(100,201]$ 的 $21$ 個質數中，恰有 $137$ 與 $173$ 被約掉。

固定 $p$ 後，可以估計 $B_s$ 在 $0\le s\le r$ 的零點數。若 $B_s=B_{s+\ell}=0$（模 $p$），將兩者之差除以第一個二項式項，再用相鄰項的比值化簡，則

$$
\sum_{i=0}^{\ell-1}\prod_{j=1}^i
\frac{2s+2j+1}{4(s+j+1)}=0\pmod p .
$$

清除分母後是至多 $\ell-1$ 次的多項式。對 $\ell<p/2$，在 $s=-3/2$ 時，第一項等於一、其餘項的首分子全為零，而共同分母非零，所以多項式非零。因而長度恰為 $\ell$ 的相鄰零點間隔至多有 $\ell-1$ 個。若以 $H=\lfloor p^{1/3}\rfloor$ 為分界，長度不超過 $H$ 的間隔總數為 $O(H^2)$，其餘間隔因總長度不超過 $r$ 而至多 $r/H$ 個。因此 $B_s$ 在這段範圍內只有 $O(p^{2/3})$ 個零點。

令 $C_n$ 為 $(n,2n+1]$ 中被約掉的質數的對數總和。對 $N\le n\le2N$ 按質數交換加總，得到 $\sum C_n=O(N^{5/3})$。理由是每個 $p\le4N+1$ 至多對 $O(p^{2/3})$ 個 $n$ 作出貢獻，而 $\sum_{p\le4N+1}\log p=O(N)$。故對任意固定 $\eta>0$，滿足 $C_n\ge\eta n$ 的 $n\le X$ 只有 $O_\eta(X^{2/3})$ 個。再用質數定理 $\sum_{n<p\le2n+1}\log p=n+o(n)$ 和正尾項下界 $S-R_{m,n}\ge2^{-n}/(2n+3)$ 可知，對每個 $\varepsilon>0$ 及除去 $O_\varepsilon(X^{2/3})$ 個例外後的充分大 $n\le X$，都有

$$
q_{m,n}(S-R_{m,n})\ge
\exp\!\big((1-\log 2-\varepsilon)n\big)
\qquad\text{對所有 }m\le n\text{ 成立}.
$$

若 $m>n$，上節的 $3,7$ 估值估計也同樣給出一個正指數的發散下界。因此，**在密度為一的 $\pi$ 截斷位置 $n$，無論 $e$ 截到何處，分母乘上誤差都至少指數增長。** 若有無窮子列使正規化誤差趨零，從某項起它的截斷位置就只能落在稀疏的例外集合。這種子列仍待排除。[質數定理與 Chebyshev 函數](https://math.mit.edu/classes/18.785/2015fa/LectureNotes15.pdf)

### 例外截斷位置至多有對數平方個

若某個質數 $p$ 在 $n$ 與 $n+\ell$ 兩個截斷位置都被約掉，則 $B_s\equiv B_{s+\ell}\equiv0\pmod p$，其中 $s=n-(p-1)/2\equiv n+1/2\pmod p$。代入上節的差分公式，分式因子化為 $(n+j+1)/(2n+2j+3)$。清除分母後，得到 $p\mid D_\ell(n)$，其中

$$
D_\ell(n)=\sum_{i=0}^{\ell-1}
\ \prod_{j=1}^i(n+j+1)
\prod_{j=i+1}^{\ell-1}(2n+2j+3).
$$

$D_\ell(n)$ 是正整數，且 $\log D_\ell(n)\le\ell\log(2(n+\ell)+1)$。所以同時在兩個位置被約掉的質數，其對數權重總和至多是右側。

把 $[N,2N]$ 切成寬度至多 $H=\lfloor N/(1000\log N)\rfloor$ 的區塊。若某個起點為 $A$ 的區塊含四個 $C_n\ge0.28n$ 的位置，它們各自被約掉的質數權重至少為 $0.28A$，而任兩組的共同權重至多為 $H\log(4N+1)<0.002A$（$N$ 充分大）。所以四組的聯集權重至少為 $1.108A$。然而其中所有質數皆落在 $(A,2(A+H)+1]$，該區間的總權重由質數定理給出 $A+o(A)$，矛盾。因此每塊至多三個這類位置，每個倍增區間至多 $O(\log N)$ 個，累計至 $X$ 為 $O((\log X)^2)$ 個。

若 $m\le n$ 且 $q_{m,n}(S-R_{m,n})\le\exp(0.01n)$，上節的估計要求 $C_n\ge(1-\log2-0.01+o(1))n>0.28n$，所以該 $n$ 屬於以上例外。若 $m>n$，前節的 $3,7$ 估值已排除此界。故 **在前 $X$ 個截斷位置中，至多 $O((\log X)^2)$ 個位置容許任一 $m$ 達到這個誤差上界**。這大幅縮小了可能的例外集合，但仍容許從中選出無窮子列。

## 十一、代數幾何路線：指數動機的週期扭子

令 $k=\overline{\mathbb Q}$。在 Fresán–Jossen 的指數動機理論裡，$E(1)=H^0(\operatorname{Spec} k,-1)$ 的週期是 $e$。Tate 動機 $\mathbb Q(-1)=H^1(\mathbb G_m)$ 的週期可取 $2\pi i$，因 $\int_{|t|=1}dt/t=2\pi i$（逆時針）。因此把兩個週期放進同一個指數動機 $M=E(1)\oplus\mathbb Q(-1)$。

**動機伽羅瓦群可以無條件算出。** 兩個直和分量都是一維，故 $G_M\subseteq\mathbb G_m^2$。投影到 Tate 分量的伽羅瓦群 $\mathbb G_m$ 是滿射。Fresán–Jossen 命題 12.1.4 的證明用 perverse realization 說明，投影的核包含來自 $E(1)$ 的一個 $\mathbb G_m$。這一步無須使用週期猜想。因此 $G_M=\mathbb G_m^2$，動機的週期扭子是二維的。[《Exponential Motives》，命題 12.1.3–12.1.4](https://javier.fresan.perso.math.cnrs.fr/expmot.pdf)

**數值的比較點仍需額外控制。** 以 $x,y$ 為正式週期座標，週期取值映射送 $x$ 至 $e$、$y$ 至 $2\pi i$。若假設 $S=s\in k$，則它的核恰為

$$
\bigl(x+y/(2i)-s\bigr)\ \subset k[x^{\pm1},y^{\pm1}].
$$

證明是把 $y$ 換成 $2i(s-x)$。所得環 $k[x,x^{-1},(s-x)^{-1}]$ 在 $x=e$ 的取值是單射，因為 $e$ 超越。於是實際週期的比較點會落在一條曲線上，Zariski 閉包的維數只有一。

在同一假設下，卻沒有任何非平凡的整數次冪關係 $e^m(2\pi i)^n\in k^\times$。因為 $X^m(s-X)^n$ 在 $0$、$s$ 的零極點階數分別為 $m,n$。$s>0$，兩處相異，所以只要 $(m,n)\ne(0,0)$，它就是非常數有理函數，在 $X=e$ 的值必超越。對由兩個秩一比較結構組成的直和，這種乘冪關係正是縮小週期結構伽羅瓦群的角色關係。故即使假設 $S$ 代數，週期結構的群仍等於二維動機群。只證明兩個群相等，依然無法排除上述一維曲線。Fresán–Jossen 用 $\pi$ 與 $\pi+1$ 組成的週期結構示範了同型的現象。[《Exponential Motives》，定義 8.1.7、例 8.1.9(2) 及 §8.2.7](https://javier.fresan.perso.math.cnrs.fr/expmot.pdf)

因此，此路線的一個精確充分條件是證明這個特定直和的週期結構具有 Fresán–Jossen 所說的 normality，也就是實際週期代數的譜恰等於週期結構的正式扭子。這裡的 normality 涉及比較映射，與整環是否整閉是不同概念。若證出它，上面的維數矛盾就會推出 $e+\pi$ 超越。完整的指數週期猜想也會直接給出 $e,\pi$ 代數獨立。Huber–Wüstholz 已證的 Deligne $1$ 動機線性週期定理處理經典週期，未涵蓋這裡的指數分量 $E(1)$。[指數週期猜想與命題 12.1.4](https://javier.fresan.perso.math.cnrs.fr/expmot.pdf) · [Huber–Wüstholz 的 $1$ 週期定理](https://arxiv.org/abs/1805.10104)

### 把兩個週期放進同一個參數族

取 $F(z)=e^z$，以及在 $0$ 取值為零的對數分支 $L(z)=\log(1-2z)$。幾何上，前者是單點配上勢函數 $-z$ 的指數週期，後者是 $\mathbb G_m$ 上的相對週期 $\int_1^{1-2z}dt/t$。從 $0$ 到 $1$ 由下半平面繞過 $z=1/2$，相當於積分終點 $1-2z$ 從 $1$ 沿上半平面走到 $-1$，故 $L(1)=i\pi$，得到 $F(1)-iL(1)=e+\pi$。

也可以讓 $z=1$ 落在原始泰勒級數的收斂圓內。令

$$
G(z)=4\bigl(\arctan(z/2)+\arctan(z/3)\bigr)
=4\int_0^z\left(\frac{2}{4+t^2}+\frac{3}{9+t^2}\right)dt .
$$

兩個反正切都取在 $0$ 為零的分支。$\arctan(1/2)+\arctan(1/3)$ 在 $(0,\pi/2)$ 內，正切為 $1$，所以 $G(1)=\pi$。它的泰勒級數收斂半徑是 $2$。有理微分形式 $G'(z)\,dz$ 在 $2i$ 的留數為 $4/(2i)$，因此繞 $2i$ 逆時針一周時，$G$ 增加 $4\pi$。同樣，$L$ 繞 $1/2$ 逆時針一周時增加 $2\pi i$。

**$F$ 與 $G$ 在 $\mathbb C(z)$ 上代數獨立。** 若 $P(z,F(z),G(z))=0$，繞 $2i$ 任意多次，則每個 $G(z)+4k\pi$ 都是 $P(z,F(z),Y)$ 的根，其中 $k\in\mathbb Z$。在同一基點的亞純函數芽所成的域內，這些根互異，所以 $P(z,F(z),Y)$ 是零多項式。再用 $e^z$ 在 $\mathbb C(z)$ 上超越，可知原來的 $P$ 也為零。$e^z$ 的超越性可以直接看出。若清除分母後有 $\sum_{j=0}^m p_j(z)e^{jz}=0$ 且 $p_m\ne0$，沿正實軸除以 $e^{mz}$，會得到 $p_m(z)\to0$，與非零多項式矛盾。把 $4\pi$ 的增量換成 $2\pi i$，同一證明也適用於 $(F,L)$。

令 $r(z)=G'(z)$。向量 $(1,F,G)^{\mathsf T}$ 滿足係數在 $\mathbb Q(z)$ 的齊次一階系統，三個導數分別為 $0,F,r(z)\cdot1$，故 $1$ 是普通點。對應的 Picard–Vessiot 擴張為 $\mathbb C(z)(F,G)$。微分自同構恰為 $F\mapsto aF$、$G\mapsto G+b$，其中 $a\in\mathbb C^\times$、$b\in\mathbb C$。函數獨立性保證所有這些替換都給出自同構，微分方程則保證沒有其他形式，故微分伽羅瓦群為 $\mathbb G_m\times\mathbb G_a$。

**普通點與收斂性仍不足以傳遞獨立性。** 取 $V(z)=\log(1+z(z-1)/4)$ 在 $0$ 為零的分支。對數內的多項式有兩個模長為 $2$ 的單根 $(1\pm i\sqrt{15})/2$。繞其中一根會平移 $V$，所以上述論證也給出 $F,V$ 代數獨立。向量 $(1,F,V)^{\mathsf T}$ 的一階系統在 $1$ 同樣是普通的，且 $1$ 也在 $V$ 的泰勒級數收斂圓內。然而沿實區間 $[0,1]$ 的分支給出 $V(1)=0$，於是取值後出現線性關係。

原題所需的是針對 $(1,F,G)$ 的線性專門化。如果 $F(1)+G(1)=s\in\overline{\mathbb Q}$，能把這條數值關係提升成 $A(z)+B(z)F(z)+C(z)G(z)=0$，其中 $A,B,C\in\overline{\mathbb Q}[z]$ 且 $(A(1),B(1),C(1))=(-s,1,1)$，便與已證的函數獨立性矛盾。Beukers 的提升定理要求向量的各分量為 $E$ 函數。這裡 $F$ 是 $E$ 函數，$G$ 是具有對數分支的 $G$ 函數，這條特定的提升仍待證。[Beukers 的提升定理](https://annals.math.princeton.edu/2006/163-1/p08)

#### 共用偶分母的 Padé 近似

令 \(F(z)=e^z\)、\(G(z)=4(\arctan(z/2)+\arctan(z/3))\)。這裡直接近似 \(F+G\) 在 \(1\) 的值。固定 \(n\ge1\) 及 \(r,s\ge0\)，使 \(r+s=n\)。令

$$
Q(z)=\sum_{k=0}^n a_k z^{2k},\qquad B(t)=\sum_{k=0}^n a_k t^{n-k},\qquad M=2n+r.
$$

分別取 \(P_e,P_G\) 為 \(QF,QG\) 截至 \(2n\) 次的泰勒多項式。要求 \(QF-P_e\) 自 \(2n+1\) 起連續 \(r\) 個係數為零，並要求 \(QG-P_G\) 自 \(2n+1\) 起連續 \(s\) 個奇次係數為零。這是 \(n+1\) 個未知數的 \(n\) 個有理線性條件。

設 \(\mu\) 為把 \([0,1/2]\)、\([0,1/3]\) 上的 Lebesgue 測度分別經 \(u\mapsto-u^2\) 推前再相加所得的正測度，支集為 \(I=[-1/4,0]\)。由 \(G(z)=4z\int_I (1-tz^2)^{-1}d\mu(t)\)，兩組條件可寫為

$$
\sum_{k=0}^n \frac{a_k}{(M-2k)!}p(k)=0\quad(\deg p<r),
\qquad
\int_I B(t)t^j\,d\mu(t)=0\quad(0\le j<s).
$$

第一組等價性來自 \((M-2k)^{\underline j}\) 在 \(j=0,\ldots,r-1\) 時構成相應多項式空間的一組基底。忽略零係數，序列 \((a_k)\) 至少變號 \(r\) 次。否則取一個多項式，在每次變號的兩個非零係數之間各放一個單根，使上式的非零加數同號，就得到矛盾。用同樣的變號論證，第二組條件迫使 \(B\) 在 \(I^\circ\) 至少有 \(s\) 個變號根，再由笛卡兒符號法則得 \(((-1)^k a_k)\) 至少變號 \(s\) 次。

如果 \(k<\ell\) 是相鄰的非零係數指標，兩個序列在這一對上合計變號至多 \(\ell-k\) 次。奇數間距恰有一次，偶數間距有零或兩次。因此兩個序列合計變號至多 \(n\) 次。由 \(r+s=n\)，兩個下界都取等號，\(a_0a_n\ne0\)，且 \(B\) 的全部負根恰為 \(I^\circ\) 內的 \(s\) 個單根 \(\rho_1,\ldots,\rho_s\)。非零解不能有 \(a_n=0\)，所以解空間恰為一維。

**在 \(z=1\) 的兩個餘項同號。** 規定 \(a_n>0\)。對 \(QF-P_e\) 的 \(M+j\) 次係數（\(j\ge1\)），可在第一組正交條件的權重下使用函數

$$
f_j(k)=\frac1{(M-2k+1)_j}
      =\frac1{(j-1)!}\int_0^1 u^{M-2k}(1-u)^{j-1}\,du,
$$

其中 \((x)_j\) 是升階乘。\(f_j\) 在 \([0,n]\) 的 \(r\) 階導數嚴格為正，由積分中出現的因子 \((-2\log u)^r\) 可見。用 \(r\) 個節點做插值，每個節點置於一次變號的兩個非零係數之間。插值餘項與首一節點多項式同號，所以扣除被正交條件消去的插值多項式後，每個非零加數皆為正。當 \(r=0\) 時直接使用 \(f_j>0\) 與係數同號。故指數餘項的這些係數都嚴格為正，\(R_e(1)=Q(1)e-P_e(1)>0\)。

對反正切餘項，令 \(C_s(t)=\prod_{i=1}^s(t-\rho_i)\)，空乘積為 \(1\)。將 \(1/(1-t)\) 在 \(\rho_i\) 插值，再用第二組正交條件消去插值多項式，可得

$$
R_G(1)=Q(1)\pi-P_G(1)
      =\frac{4}{\prod_{i=1}^s(1-\rho_i)}
        \int_I\frac{B(t)C_s(t)}{1-t}\,d\mu(t)>0 .
$$

事實上，\(R_G(z)=4z^{2n+1}\int_I B(t)/(1-tz^2)\,d\mu(t)\)。上式的積分被積函數在 \(I\) 上非負，因為 \(B,C_s\) 在同一組根變號，靠近 \(0\) 時皆為正。清除係數的分母後，因此得到嚴格非零的整數線性形式 \(Q(1)(e+\pi)-P_e(1)-P_G(1)\)。

**兩邊都做高階消失時，逐係數整數化有階乘下界。** 若 \(r\ge1\)，在第一組正交條件取

$$
J(k)=\frac{\prod_{h=1}^{r-1}(k-(n-h))}{(r-1)!}.
$$

由 \(J(n)=1\)、\(J(n-h)=0\)（\(1\le h\le r-1\)），以及 \(|J(n-j)|=\binom{j-1}{r-1}\)（\(j\ge r\)），得到

$$
\frac{|a_n|}{r!}
\le \max_k|a_k| \sum_{j=r}^n\frac{\binom{j-1}{r-1}}{(r+2j)!}
\le \frac{2\max_k|a_k|}{(3r)!}.
$$

最後一個不等式可令 \(j=r+m\)，用 \(\binom{r+m-1}{m}\le r^m\) 及 \((3r+2m)!\ge (3r)!((3r+1)(3r+2))^m\)，再求幾何級數和。若 \(Q\) 的係數為整數，\(|a_n|\ge1\)。

另外存在絕對常數 \(C>1\)，使 \(|R_G(1)|\ge C^{-n}\max_k|a_k|\)。為見此事，設 \(W=BC_s\) 及 \(d=n+s\)。\(\mu\) 的密度在 \(I\) 上幾乎處處至少為 \(1\)，而 \(1-t\le5/4\)、\(\prod_i(1-\rho_i)\le(5/4)^s\)。由插值公式，\(|R_G(1)|\) 至少為 \((4/5)^s\int_I|W(t)|\,dt\) 的固定正倍數。Markov 不等式給出 \(\|W'\|_I\le8d^2\|W\|_I\)，從而 \(\int_I|W(t)|\,dt\) 至少為 \((d+1)^{-2}\|W\|_I\) 的常數倍。把 \(W((x-1)/8)\) 展成 Chebyshev 多項式，係數至多 \(2\|W\|_I\)，而 \(|z|=1\) 時 \(|8z+1|\le9\)，所以 \(\sup_{|z|=1}|W(z)|\le C_0^d\|W\|_I\)，其中 \(C_0\) 為絕對常數。最後 \(|z|=1\) 時 \(|C_s(z)|\ge(3/4)^s\)，所以 Cauchy 係數估計給出 \(\max_k|a_k|\le (4/3)^s\sup_{|z|=1}|W(z)|\)。合併並吸收多項式因子即得所求。

由兩個餘項同號，逐係數整數化後有

$$
\big|Q(1)(e+\pi)-P_e(1)-P_G(1)\big|
\ge C^{-n}\frac{(3r)!}{2r!}.
$$

當 \(r\log(r+1)/n\to\infty\) 時，這個下界趨向無窮，包含 \(r\ge\delta n\) 的平衡選法。這個構造已解決非零性。要用它證無理性，仍須得到絕對值趨近零的整數線性形式。下界容許研究 \(r=O(n/\log n)\) 的不平衡選法，也容許只將 \(Q(1)\) 與 \(P_e(1)+P_G(1)\) 整數化。後一選法保留了所需的整數線性形式，且係數 \(a_n\) 未必為整數。背景參考 [Rivoal 的指數與對數函數同時 Padé 近似](https://www.numdam.org/articles/10.5802/jtnb.914/)。

只整數化取值時，可將問題寫成一個最大公因數估計。先取 \(Q\) 為本原整係數多項式，令 \(A=Q(1)\)、\(P_e(1)+P_G(1)=u/v\)，其中 \(u/v\) 已約分且 \(v>0\)。整數化這兩個值的最小正倍率為 \(v/\gcd(vA,u)=v/\gcd(A,u)\)，由 Bézout 恆等式可知。因此對 \(r\ge1\)，經此法得到的正整數線性形式至少為

$$
C^{-n}\frac{(3r)!}{2r!}\frac{v|a_n|}{\gcd(A,u)}.
$$

若仍取平衡選法，且希望這些線性形式趨近零，就至少需要 \(\log\bigl(\gcd(A,u)/(v|a_n|)\bigr)\ge 2r\log r-O(n)\)。這是評估取值後是否值得約分的一個必要條件。

**可從 \(v\) 中消去的一段質數。** 設 \(Q\) 為整係數，\(r\ge1\) 且 \(c=\lceil r/2\rceil\le s\)。對滿足

$$
p>5,\qquad \max(M/2,2s)<p<2n
$$

的質數 \(p\)，令 \(h=(p-1)/2\)、\(k_0=n-h\)。則 \(1\le k_0\le r\)。事實上

$$
a_0\equiv a_1\equiv\cdots\equiv a_{k_0+c-1}\equiv0\pmod p,
\qquad p\nmid v.
$$

先取反正切條件中次數為 \(m=2n+1+2j\) 的前 \(c\) 列，\(0\le j<c\)。這些次數都不超過 \(M<2p\)。將一列乘 \(p\) 再取模 \(p\)，只有 \(m-2k=p\) 的項可能存留，其指標是 \(k=k_0+j\)。這正是 \(G\) 的 \(p\) 次係數乘 \(p\)，模 \(p\) 等於 \(4(-1)^h(2^{-1}+3^{-1})\)，因 \(p>5\) 而非零。這 \(c\) 列迫使 \(a_{k_0},\dots,a_{k_0+c-1}\) 全部被 \(p\) 整除。

再取指數條件的次數 \(2n+1\le m\le M\)。仍乘 \(p\) 再取模 \(p\)。由 Wilson 定理，當 \(m-2k\ge p\) 時，權重 \(p/(m-2k)!\) 模 \(p\) 等於 \(-1/(m-p-2k)!\)，其餘權重模 \(p\) 為零。此處最大的存留指標為 \(\lfloor(M-p)/2\rfloor=k_0+c-1\)。已知的 \(c\) 個零將方程縮到 \(0\le k<k_0\)，而這些指標在每一列都滿足 \(m-2k\ge p\)。改用共同權重 \(1/(M-p-2k)!\) 後，這 \(r\) 列對應到在 \(k\) 上由零次到 \(r-1\) 次的降階乘基底。由 \(k_0\le r\)，且節點 \(0,\ldots,k_0-1\) 在 \(\mathbb F_p\) 中互異，可用插值逐一抽出節點權重，得到 \(a_0,\ldots,a_{k_0-1}\equiv0\bmod p\)。

最後，計算 \(P_e(1)\) 和 \(P_G(1)\) 時只用到不超過 \(2n\) 次的係數。若其中某一項的分母含 \(p\)，其來自 \(F\) 或 \(G\) 的原始次數至少為 \(p\)，故它乘上的 \(a_k\) 滿足 \(k\le\lfloor(2n-p)/2\rfloor=k_0-1\)。因 \(2n<2p\)，分母至多含一次 \(p\)，所以該因數必被 \(a_k\) 約掉。這項結論分別適用於 \(P_e(1)\) 與 \(P_G(1)\)。例如在 \(r=\lfloor n/2\rfloor\) 時，約在 \(5n/4\) 到 \(2n\) 之間的質數都可這樣排除。這個區間的質數乘積對 \(\log v\) 的節省至多為 \(O(n)\)，由質數定理可知。平衡階數所需的 \(2r\log r-O(n)\) 仍要求掌握其餘的整除性，尤其是分子 \(u\) 與 \(A\) 的公因數。

**指數端階數固定時的下界。** 仍取 \(a_n>0\)。在證明指數餘項為正時，可只保留 \(M+1\) 次係數，再只保留扣除插值多項式後 \(k=n\) 的一項。對 \(f_1(k)=1/(M+1-2k)\)，在變號節點 \(x_1,\ldots,x_r\) 作插值，其確切餘項等於

$$
\frac{1}{M+1-2k}\prod_{j=1}^r\frac{2(k-x_j)}{M+1-2x_j}.
$$

把節點取在變號的兩個非零指標的中點，並由右向左數。第 \(j\) 個節點與 \(n\) 的距離至少為 \(j-1/2\)，因為節點是互異的半整數或整數，且相鄰兩個變號區間的內部互不相交、兩者中點至少相距 \(1\)。代入 \(k=n\)，每個分式隨距離增加而增加，遂有

$$
R_e(1)\ge\frac{a_n}{(r+1)!}\prod_{j=1}^r\frac{2j-1}{r+2j}
\ge \frac{a_n}{(r+1)(3r)^r}\qquad(r\ge1).
$$

最後一步用 \(2j-1\ge j\) 及 \(r+2j\le3r\)。當 \(r=0\) 時，指數餘項的第一項便給出 \(R_e(1)\ge a_n\)。因此逐係數整數化的方式若要產生趨零的整數線性形式，必須同時令 \(r\to\infty\) 且 \(r=O(n/\log n)\)。若只整數化取值，這個下界還要乘上 \(v/\gcd(A,u)\)，故在固定 \(r\) 下至少需要 \(\gcd(A,u)/(v a_n)\to\infty\)。

**逐係數整數化在全部階數下的指數下界。** 對上述固定的 \(G(z)=4(\arctan(z/2)+\arctan(z/3))\)，令

$$
\mathcal R=R_e(1)+R_G(1),\qquad
\beta=\log(9+4\sqrt5),\qquad \kappa=1-\frac{\beta}{3}>0 .
$$

若 \(Q\) 的係數全為整數，且 \(a_n>0\)，則沿任何 \(n\to\infty\) 的階數選擇都有

$$
\liminf_{n\to\infty}\frac{\log\mathcal R}{n}\ \ge\ \kappa .
$$

第一步是提高末項係數的算術下界。對 \(p>5\) 且 \(n<p\le 2s-1\) 的質數，取 \(QG\) 的 \(2n+p\) 次條件。被乘上的 \(G\) 係數之次數 \(2n+p-2k\) 是介於 \(p\) 與 \(3p\) 之間的奇數。唯一可被 \(p\) 整除的次數是 \(p\)，對應 \(k=n\)。乘 \(p\) 再模 \(p\) 後，該係數是 \(\pm 4(2^{-1}+3^{-1})\ne0\)。所以 \(p\mid a_n\)。由質數定理，當 \(r=o(n)\) 時，

$$
\log a_n\ge\sum_{\substack{n<p\le 2s-1\\p>5}}\log p=n-o(n).
$$

第二步是用反正切餘項估計 \(B\) 在原點附近的低次係數。根記為 \(x_i=-\rho_i\in(0,1/4)\)，依大小排序。\(C_s(-x)\) 乘上符號 \((-1)^s\) 後，是權測度 \(|B(-x)/C_s(-x)|w(x)\,dx\) 的首一正交多項式，其中 \(w(x)=(1+\mathbf 1_{[0,1/9]}(x))/(2\sqrt{x})\)。令 \(N=s+\lceil r/2\rceil\)，並設 \(\lambda_1\le\cdots\le\lambda_N\) 為固定權 \(w(x)\,dx\) 的 \(N\) 點 Gauss 節點。多項式 \(D(x)=|B(-x)/C_s(-x)|\) 在區間上等於固定符號乘上一個 \(r\) 次多項式，且為正。Gauss 求積對 \(\int D f g\,w\,dx\) 和 \(\int x D f g\,w\,dx\) 都精確，其中 \(\deg f,\deg g<s\)，所需最高次數為 \(r+2s-1\le2N-1\)。因此 \(x_i\) 是對角矩陣 \(\operatorname{diag}(\lambda_1,\ldots,\lambda_N)\) 壓縮到 \(s\) 維子空間的特徵值。此子空間由次數小於 \(s\) 的多項式在節點取值，再乘以求積權重與 \(D(\lambda_i)\) 之積的平方根得到。由特徵值交錯，

$$
\lambda_i\le x_i\le\lambda_{i+N-s},\qquad
C_s(0)\ge\prod_{j=1}^N\lambda_j,\qquad
C_s(1)\le\prod_{j=1}^N(1+\lambda_j).
$$

固定權的首一正交多項式的 \(L^2(w)\) 範數不超過首一 Chebyshev 多項式的範數，故為 \(O(16^{-N})\)。因 \(w\ge1\)，一階 Markov 不等式由 \(L^2(w)\) 範數給出至多相差 \(O(N)\) 的一致範數。零點都在 \([0,1/4]\)，所以漸近極值多項式的零點分布定理給出反正弦分布 \(\nu\)。為了使用在原點無界的 \(\log x\)，將 \(w\) 與 \(w_0=1/(2\sqrt{x})\) 比較。因 \(w_0\le w\le 2w_0\)，Rayleigh 商的極小極大原理給出 \(\lambda_i\ge\lambda_i^{(0)}/2\)。對 \(w_0\) 作 \(x=u^2/4\) 代換後，\(\lambda_i^{(0)}\) 是 \(2N\) 次 Legendre 多項式的正根平方除以 \(4\)。Legendre 根的標準角度界給出 \(\lambda_i\gg(i/N)^2\)。因此靠近零的 \(\log x\) 項一致可積。具體而言，若 \(\lambda_i\le b\)，則 \(i\ll N\sqrt b\)，這些項的 \(-\log\lambda_i\) 平均和至多為 \(O(\sqrt b(1+|\log b|))\)。可先對 \(\log\max(x,b)\) 取極限，再令 \(b\downarrow0\)。[Gauss 求積與 Jacobi 矩陣](https://dlmf.nist.gov/3.5.v) · [Saff–Stylianopoulos，定理 1.1](https://www.math.vanderbilt.edu/saffeb/texts/251.pdf) · [Legendre 零點角度界](https://dlmf.nist.gov/18.16.E3)

以 \(x=(1-\cos\theta)/8\)、\(0\le\theta\le\pi\) 參數化 \(\nu\)，可得

$$
\int\log x\,d\nu(x)=-\log16,\qquad
\int\log(1+x)\,d\nu(x)=\log\frac{9+4\sqrt5}{16}.
$$

第二式可寫 \(1+x=\frac{9+4\sqrt5}{16}|1-(9-4\sqrt5)e^{i\theta}|^2\) 後對數積分。於是當 \(r=o(n)\) 時 \(N=n+o(n)\)，上面的乘積界給出 \(C_s(1)/C_s(0)\le\exp(\beta n+o(n))\)。

令 \(W=B C_s\) 及 \(H=\max_{0\le t\le\epsilon}|B(t)|\)。先前的正積分公式與 Markov 不等式給出 \(\|W\|_I\ll (n+1)^2 C_s(1) R_G(1)\)。用 Chebyshev 展開將估計從 \(I\) 延伸到 \([0,\epsilon]\)，所得倍數至多為 \(O(n)\exp(2n\operatorname{arcosh}(1+8\epsilon))\)。又 \(C_s(t)\ge C_s(0)\) 對 \(t\ge0\) 成立。因此給定 \(\delta>0\)，固定足夠小的 \(\epsilon>0\) 就有

$$
H\ \le\ R_G(1)\exp((\beta+\delta)n+o(n)).
$$

反過來，把 \(B\) 在 \([0,\epsilon]\) 作 Chebyshev 展開。由 \(T_i^{(j)}(1)=\prod_{\ell=0}^{j-1}(i^2-\ell^2)/(2j-1)!!\) 及端點的對稱性，對 \(j\ge1\) 有

$$
|a_{n-j}|\ \le\ 2(n+1)H\,\frac{(4/\epsilon)^j n^{2j}}{(2j)!}.
$$

代入先前用 \(J(n-j)\) 得到的加權係數不等式，右邊的和去掉共同因子 \(2(n+1)H\) 後，其第 \(j\) 項是

$$
b_j=\binom{j-1}{r-1}\frac{(4/\epsilon)^j n^{2j}}{(2j)!(r+2j)!},\qquad j\ge r .
$$

若 \(r\asymp n/\log n\)，則 \(b_{j+1}/b_j=O_\epsilon(n^2/r^3)=o(1)\) 一致成立，因二項係數比值 \(j/(j-r+1)\le r\)，而兩個階乘各多乘兩個至少為 \(2r\) 的因子。故和至多為 \(2b_r\)。整理後得到

$$
H\ \ge\ \frac{a_n(2r)!(3r)!}{4(n+1)r!(4/\epsilon)^r n^{2r}}
       \ =\ a_n\exp(2r\log r-o(n))
$$

的下界，其中使用 Stirling 公式及 \(r\log(n/r)=o(n)\)。結合 \(H\) 的上界，這給出 \(\log R_G(1)\ge\log a_n+2r\log r-(\beta+\delta)n-o(n)\)。

最後，假若對無窮多個 \(n\) 有 \(\log\mathcal R/n\le\gamma\)，其中 \(\gamma<\kappa\)，先前的粗階乘下界迫使 \(r=O(n/\log n)\)。指數餘項的下界 \(\log R_e(1)\ge\log a_n-r\log r-O(r+\log(r+1))\) 與 \(\log a_n\ge n-o(n)\) 再迫使 \(r\asymp n/\log n\)，並排除 \(r=0\)。令 \(y=r\log r/n\)，兩個正餘項遂給出

$$
\frac{\log\mathcal R}{n}
\ge\max(1-y,\,1+2y-\beta-\delta)-o(1)
\ge 1-\frac{\beta+\delta}{3}-o(1).
$$

取 \(\delta>0\) 使最右邊的極限下界大於 \(\gamma\)，即得矛盾。這排除了這一對函數的共用偶分母在逐係數整數化下的全部階數。若只整數化取值，取 \(Q\) 為本原整係數再乘 \(v/\gcd(A,u)\)，所以沿任何能使約分後的形式 \(L\to0\) 的序列，必要條件是 \(\liminf n^{-1}\log(\gcd(A,u)/v)\ge\kappa\)。這個條件涉及取值後的算術，正交估計本身尚未決定其是否成立。

**取值後約分的有限檢查。** 以 Bareiss 消去法在整數上解條件矩陣，取 \(a_n>0\) 的本原解，代回逐列檢查核向量。再用

$$
A=\sum_{k=0}^n a_k,\qquad
\frac uv=\sum_{k=0}^n a_k\left(
\sum_{j=0}^{2n-2k}\frac1{j!}
+4\sum_{h=0}^{n-k-1}\frac{(-1)^h(2^{-2h-1}+3^{-2h-1})}{2h+1}
\right)
$$

計算已約分的取值，並令 \(L=(v A(e+\pi)-u)/\gcd(A,u)\)。例如 \(n=2,r=1\) 得 \((a_0,a_1,a_2)=(-4500,-3,38)\)，\(A=-4465\)，\(u/v=-235753/9\)，故 \(L=235753-40185(e+\pi)\)。

檢查 \(n=2,4,6,8,10,12,16,20,24,26\) 和 \(r\in\{0,1,\lfloor n/4\rfloor,\lfloor n/2\rfloor\}\) 共 36 組不同的 \((n,r)\)。用 \(e\) 的階乘級數和 Machin 公式的交錯級數計算 \(e+\pi\) 的定點區間。以 \(10^{-480}\) 為單位截斷每一項與整個級數，在乘上整數係數前，總誤差小於 \(10^{-474}\)。由區間下端檢查，全部樣本的 \(L>1\)。其中幾個平衡階數的結果如下。

| \(n\) | \(r\) | \(\gcd(A,u)\) | \(v\) 的十進位位數 | \(\log_{10}L\) 約值 |
|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 2 | 9.653 |
| 8 | 4 | 4 | 6 | 45.045 |
| 12 | 6 | 4 | 7 | 114.979 |
| 20 | 10 | 16 | 17 | 348.984 |
| 26 | 13 | 16 | 24 | 624.727 |

有限樣本顯示分子的公因數可以很小。要排除或建立取值後約分的漸近效果，仍需一致的公因數估計。

#### 縮短反正切積分區間與質數整除性

改取固定的

$$
G_*(z)=4\sum_{\ell=1}^m c_\ell\arctan(d_\ell z),\qquad
c_\ell,d_\ell\in\mathbb Q_{>0},\qquad 0<a=\max_\ell d_\ell^2<1,
$$

並要求 \(G_*(1)=\pi\)。延續同一個共用偶分母的條件，仍令 \(r+s=n\)。對應的正測度改為把各 \([0,d_\ell]\) 的 Lebesgue 測度經 \(u\mapsto-u^2\) 推前後，以權重 \(c_\ell\) 相加，支集為 \([-a,0]\)。因此原先的變號、單根、唯一性與兩個餘項同號的論證仍成立。以下分開估計縮短區間的收益與整係數的成本。

**一族互不重疊的質數區間。** 設

$$
m_j=\sum_{\ell=1}^m\frac{c_\ell d_\ell^{2j+1}}{2j+1}
    =\int_0^a x^j w_*(x)\,dx,\qquad
w_*(x)=\frac{\sum_\ell c_\ell\mathbf 1_{[0,d_\ell^2]}(x)}{2\sqrt x}.
$$

任意固定 \(J\ge0\) 的 Hankel 矩陣 \((m_{i+b})_{0\le i,b\le J}\) 在有理數上正定，因其二次型是多項式平方的正積分。故除去有限多個質數後，該矩陣在模 \(p\) 的意義下可逆。

對固定 \(J\)，考慮

$$
\frac{n}{J+1}<p\le\frac{2s-1}{2J+1}.
$$

這段內的質數滿足 \(\lfloor n/p\rfloor=J\)。當 \(n\) 夠大時，\(p\) 是奇數，\(p^2>4n\)，且避開上述有限集合與 \(c_\ell,d_\ell\) 的分母所含的質數。取 \(QG_*\) 的 \(2n+p(2i+1)\) 次係數條件，其中 \(i=0,\ldots,J\)。它們正是所要求為零的奇次係數，因 \(p(2J+1)\le 2s-1\)。

每一列乘 \(p\) 再取模 \(p\)。由於泰勒係數的原始次數小於 \(4n\)，其中的分母至多含一次 \(p\)。只有 \(k\equiv n\bmod p\) 的項會留下，令 \(k=n-bp\)，則 \(0\le b\le J\)。此時 \(G_*\) 的係數來自 \(p(2i+2b+1)\) 次，故乘 \(p\) 後在模 \(p\) 下等於 \(4(-1)^{(p-1)/2+i+b}m_{i+b}\)，其中用到 \(d_\ell^p\equiv d_\ell\bmod p\)。取出列與欄的符號後，剩下的正是上述 Hankel 矩陣。因此得到

$$
a_n\equiv a_{n-p}\equiv\cdots\equiv a_{n-Jp}\equiv0\pmod p .
$$

不同 \(J\) 的質數區間互不重疊。若 \(r=o(n)\)，對有限多個 \(J\) 相加並用質數定理，最後再讓 \(J\) 的截點趨向無窮，可得

$$
\liminf_{n\to\infty}\frac{\log a_n}{n}
\ \ge\ \sum_{J\ge0}\left(\frac1{J+\frac12}-\frac1{J+1}\right)
\ =\ 2\log2 .
$$

最後的和可寫成 \(\lim_{N\to\infty}2(H_{2N}-H_N)\)，其中 \(H_N\) 是調和數。先前只取 \(J=0\)，所以得到的是較弱的常數 \(1\)。

**縮短支集後的估計。** 在上節 Gauss 求積壓縮論證，固定權改成 \(w_*\)。它仍被 \(x^{-1/2}\) 的兩個正常數倍夾住，所以節點在原點附近的 \(i^2/N^2\) 下界與反正弦零點分布同樣適用。把反正弦分布參數化為 \(x=a(1-\cos\theta)/2\)，兩個對數積分變為

$$
\int\log x\,d\nu=\log(a/4),\qquad
\int\log(1+x)\,d\nu=2\log\frac{1+\sqrt{1+a}}2.
$$

因此 \(C_s(1)/C_s(0)\le\exp(\beta(a)n+o(n))\) 當 \(r=o(n)\)，其中

$$
\beta(a)=\log\frac{(1+\sqrt{1+a})^2}{a}.
$$

Chebyshev 外推在 \([0,\epsilon]\) 的代價仍可任意降到 \(\exp(\delta n)\)，只須固定夠小的 \(\epsilon\)。上節的加權係數估計全數適用，故在 \(r\asymp n/\log n\) 時，令 \(y=r\log r/n\)，得到

$$
\frac{\log(R_e(1)+R_{G_*}(1))}{n}
\ge\max\bigl(2\log2-y,\ 2\log2+2y-\beta(a)-\delta\bigr)-o(1)
$$

對任何固定 \(\delta>0\) 成立。同樣用先前的粗階乘界與指數餘項界，把可能低於極小值的序列逼進 \(r\asymp n/\log n\)，再令 \(\delta\downarrow0\)，即得所有階數下的下界

$$
\liminf_{n\to\infty}\frac{\log(R_e(1)+R_{G_*}(1))}{n}
\ge 2\log2-\frac{\beta(a)}3 .
$$

右側為正恰在 \(a>256/3969\)。原公式的 \(a=1/4\) 也適用，將其指數下界常數由 \(1-\tfrac13\log(9+4\sqrt5)\) 提高到 \(2\log2-\tfrac13\log(9+4\sqrt5)\)。

**兩個較短區間的 \(\pi\) 公式。** 由 \(\tan(2\arctan(1/3))=3/4\)，再加 \(\arctan(1/7)\) 的正切為 \(1\)，且角和在 \((0,\pi/2)\)。所以可以取 \(G_*(z)=4(2\arctan(z/3)+\arctan(z/7))\)。此時 \(a=1/9\)，右側的常數 \(2\log2-\tfrac13\log(19+6\sqrt{10})>0\)。因此這個較短區間下的逐係數整數化也無法產生趨零餘項。

再短一點，可用 \(\arctan(1/2)=\arctan(1/4)+\arctan(2/9)\)，以及 \(\arctan(1/3)=\arctan(1/4)+\arctan(1/13)\)。這給出 \(G_*(z)=4(2\arctan(z/4)+\arctan(2z/9)+\arctan(z/13))\)，使 \(a=1/16\) 與 \(\beta(a)=2\log(4+\sqrt{17})\)。如果逐係數整數化的餘項和能趨零，任何 \(y=r\log r/n\) 的極限點都必須落在

$$
\left[\,2\log2,\ \log(4+\sqrt{17})-\log 2\,\right]
\ \approx\ [1.38629,\,1.40157] .
$$

用相同的精確消去和取值約分，在 \(n=8,12,16,20,24,30\) 各取最接近 \(y=1.394\) 的整數 \(r\)，分別檢查原公式與兩個短區間公式，一共 \(18\) 組。在 \(e+\pi\) 的定點區間誤差小於 \(10^{-474}\) 下，所有取值後約分的形式 \(L\) 仍大於 \(1\)。例如 \(n=24,r=13\) 時，三個公式的 \(\log_{10} L\) 分別約為 \(506.545,834.204,1280.240\)。對應的既約分母 \(v\) 有 \(21,38,59\) 位，公因數 \(\gcd(A,u)\) 分別是 \(16,1,2\)。這只檢查了有限階數。\(1/4\) 公式的狹窄階數範圍與取值後約分的漸近行為仍待判定。

#### 同時要求分子與分母為整係數時的質數冪下界

固定上節的任一 \(G_*\)。取整係數偶分母 \(Q(z)=\sum a_k z^{2k}\)，令 \(N=2n\)，\(P(z)=P_e(z)+P_{G_*}(z)=[Q(z)(e^z+G_*(z))]_{\le N}\)。記 \(d\) 為使 \(dP\) 有整係數的最小正整數。本節的算術估計只用截斷公式與偶性，接到餘項下界時才用 Padé 正交條件。

取奇質數 \(p>\sqrt N\)，避開 \(G_*\) 的有理常數分母所含的固定有限集合，並令

$$
J=\lfloor N/p\rfloor,\qquad e_p=v_p(d),\qquad u_p=\max(1,e_p).
$$

則 \(p^{u_p}Q(z)e^z\) 的前 \(N+1\) 個係數都在 \(\mathbb Z_p\)。因為 \(p^{u_p}P\) 有此性質，且 \(G_*\) 在這些次數的係數分母至多含一次 \(p\)，所以 \(p^{u_p}QG_*\) 也有此性質。以下證明

$$
2e_p+3v_p(a_0)\ \ge\ 2J-2.
$$

使用 Artin–Hasse 指數級數 \(E_p(z)=\exp(\sum_{j\ge0}z^{p^j}/p^j)\)。它是 \(\mathbb Z_p[[z]]\) 的單位，可由乘積

$$
E_p(z)=\prod_{\substack{m\ge1\\p\nmid m}}(1-z^m)^{-\mu(m)/m}
$$

看出，其中 \(\mu\) 為 Möbius 函數。取形式對數即可驗證乘積，且每個指數都在 \(\mathbb Z_p\)，故二項式展開係數在 \(\mathbb Z_p\)。因 \(p^2>N\)，將 \(p^{u_p}Qe^z\) 除以此單位，等價於得到 \(p^{u_p}Q(z)e^{-z^p/p}\) 在 \(N\) 次以前的 \(p\) 整性。[Artin–Hasse 原論文](https://doi.org/10.1007/BF02940607)

在這個乘積只取 \(z^p\) 的整數次冪。令 \(q(T)=\sum_{i\ge0}([z^{pi}]Q)T^i\)，則 \(q\) 是偶多項式，且 \(q(0)=a_0\)。令 \(f(U)=q(pU)e^{-U}\)。把 \(T\) 換為 \(pU\)，可得 \(v_p([U^j]f)\ge j-u_p\) 對 \(0\le j\le J\) 成立。設

$$
t=\max\!\left(0,\left\lfloor\frac{2(J-u_p+1)}{3}\right\rfloor\right).
$$

當 \(t>0\) 時，\(i<t\) 的偶數指標有 \(k=\lceil t/2\rceil\) 個。取連續 \(k\) 列 \(j=t+u_p,\ldots,J'=t+u_p+k-1\)，其中 \(J'\le J\)。這些 \([U^j]f\) 都被 \(p^t\) 整除，且 \(q(pU)\) 中次數 \(i\ge t\) 的係數也被 \(p^t\) 整除。於是只留下 \(k\) 個未知數 \(p^i[T^i]q\)，其中 \(0\le i<t\) 且 \(i\) 為偶數。吸收列與欄的符號後，矩陣元素為 \(1/(j-i)!\)。

將第 \(i\) 欄乘以 \(p\)-單位 \((J'-i)!\)，並反轉列順序，矩陣元素化成 \((J'-i)^{\underline{J'-j}}\)。這些降階乘的次數從 \(0\) 到 \(k-1\)，節點 \(J'-i\) 在模 \(p\) 下互異，因為 \(0\le J'<p\)。因此矩陣可逆，全部未知數都被 \(p^t\) 整除，尤其 \(v_p(a_0)\ge t\)。由 \(3t\ge2(J-u_p)\) 及 \(u_p-e_p\le1\)，即得所求局部界。當 \(t=0\) 時同一不等式由 \(v_p(a_0)\ge0\) 成立。

令 \(\mathcal P_n\) 是上述合格質數在 \((\sqrt{2n},n]\) 內的集合，記 \(d_{\mathcal P_n}=\prod_{p\in\mathcal P_n}p^{v_p(d)}\)。由 \(\sum_{p\le x}(\log p)/p=\log x+O(1)\)、\(\sum_{p\le x}\log p=O(x)\)，可得 \(\sum_{p\in\mathcal P_n}J\log p=n\log n+O(n)\)。相加得到

$$
\log d_{\mathcal P_n}+\frac32\log |a_0|\ \ge\ n\log n-O(n).
$$

因此若 \(Q,P\) 全為整係數，\(d=1\) 就迫使 \(\log |a_0|\ge \tfrac23 n\log n-O(n)\)。先前對固定正測度的正餘項估計是 \(R_e(1)+R_{G_*}(1)\ge C^{-n}\max_k|a_k|\)，取 \(a_n>0\)。故在此整係數條件下，

$$
\log\bigl(R_e(1)+R_{G_*}(1)\bigr)\ \ge\ \frac23 n\log n-O(n).
$$

這同時排除 \(1/4\) 公式和任意固定、最大反正切斜率小於 \(1\) 的正項公式，只要要求 \(Q\) 與合併的 \(P\) 都有整係數。常數可依所選的公式而變動。[Selberg，式 (1.4)、(1.9)](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf)

若只在 \(z=1\) 整數化，仍先取本原整係數 \(Q\)，令 \(A=Q(1)\)、\(P(1)=u/v\) 為既約分數，\(g=\gcd(A,u)\)。若約分後的線性形式 \(L=(v/g)(R_e(1)+R_{G_*}(1))\) 小於 \(1\)，則正餘項下界給出 \(\log |a_0|\le O(n)+\log(g/v)\)。利用 \(v\mid d\)，可將上面的局部估計寫成必要條件

$$
\log (d/v)_{\mathcal P_n}+\frac32\log g-\frac12\log v\ \ge\ n\log n-O(n).
$$

這把取值後的縮減分成兩個可以精確計算的量。若 \(g\) 僅有 \(\exp(O(n))\) 的大小，則從係數分母 \(d\) 到取值分母 \(v\) 的過程，至少要消掉 \(\exp(n\log n-O(n))\) 的質數冪乘積。此處的必要條件尚未決定這種縮減是否在無窮多個階數發生。

#### 取值分母的最高質數冪與指數消失區間

仍用 \(N=2n\)、\(M=2n+r\)、\(P=[Q(e^z+G_*)]_{\le N}\)，並讓 \(d\) 與 \(v\) 分別為 \(P\) 的係數公分母與 \(P(1)\) 的既約分母。取 \(\sqrt M<p\le n\) 的奇質數，避開 \(G_*\) 的有理常數分母。令

$$
J=\lfloor N/p\rfloor,\quad \Delta=N-Jp,\qquad
E_h(z)=\sum_{j=0}^h \frac{z^j}{j!}.
$$

當 \(0\le j<p\) 且 \(Jp+j\le M\) 時，從 \((Jp+j)!\) 提出 \(J\) 個 \(p\) 的倍數，再用 Wilson 定理，有 \(p^J/(Jp+j)!\equiv (-1)^J/(J!j!)\bmod p\)。因 \(J\ge2\)，\(p^J QG_*\) 的係數在 \(N\) 次以前模 \(p\) 為零。因此

$$
p^J P(z)\ \equiv\
\frac{(-1)^J}{J!}\,z^{Jp}[Q(z)E_{\Delta}(z)]_{\le\Delta}
\pmod p.
$$

這給出兩個精確判準。由 \(E_\Delta\) 的常數項為 \(1\)，\(v_p(d)=J\) 當且僅當 \(a_0,\ldots,a_{\lfloor\Delta/2\rfloor}\) 中至少一個模 \(p\) 非零。代入 \(z=1\)，\(v_p(v)=J\) 當且僅當

$$
\sum_{k=0}^{\lfloor\Delta/2\rfloor}a_k
     \sum_{j=0}^{\Delta-2k}\frac1{j!}\ \not\equiv\ 0\pmod p .
$$

所以當 \(d\) 已含 \(p^J\) 時，這個和式模 \(p\) 為零恰好代表最高那一層在取值時消掉。若 \(v_p(d)<J\)，則須另查較低的層。相同的 Wilson 化簡用在 \([z^m]Qe^z=0\) 亦給出 \([z^h]Qe^z\equiv0\bmod p\)，其中 \(\Delta<h\le\min(\Delta+r,p-1)\)。這裡的後一式是低次指數級數在 \(\mathbb F_p\) 上的方程，其分母皆為單位。

**消失區間含有完整的 \(p\) 段時，可同時除掉較低的質數冪。** 假設 \(m=Lp+h\)（\(0\le h<p\)）的整段落在 \([N+1,M]\) 的 \(L\)，恰有 \(K\ge1\) 個，記為 \(L_0,\ldots,L_1\)。則

$$
v_p(a_k)\ \ge\ \max(0,2K-\lfloor2k/p\rfloor),\qquad
v_p(v)\ \le\ v_p(d)\ \le\ \max(1,J-2K).
$$

證明時把 \(2k\) 寫成 \(bp+c\)，其中 \(0\le c<p\)，並令 \(X_{b,c}=p^b a_k\)。將每列指數消失條件乘 \(p^L\) 後，\(X_{b,c}\) 的係數是 \(p^{L-b}/((L-b)p+h-c)!\)，若階乘指標為負則該項省略。因 \(p^2>M\)，這個係數在 \(\mathbb Z_p\)，且其模 \(p\) 的值為

$$
\begin{cases}
\dfrac{(-1)^{L-b}}{(L-b)!(h-c)!},&c\le h,\\
0,&c>h .
\end{cases}
$$

只須保留 \(b<2K\) 的未知數，因其餘 \(X_{b,c}\) 已被 \(p^{2K}\) 整除。由 \(Kp\le r\le n\)，所有符合 \(b+c\) 為偶數的保留指標都對應到某個 \(0\le k\le n\)，且 \(L_0\ge2K\)。對每個 \(L\)，模 \(p\) 下的 \(h\) 列是一個常數項為 \(1\) 的指數卷積，因此可以反解，分離不同 \(c\)。固定 \(c\) 後，\(b\) 遍歷 \(0,\ldots,2K-1\) 中與 \(c\) 同奇偶的 \(K\) 個指標。吸收符號、將第 \(b\) 欄乘上 \((L_1-b)!\)，再反轉 \(L\) 的順序，所得元素是 \((L_1-b)^{\underline{L_1-L}}\)。這是 \(K\) 個互異節點上的零至 \(K-1\) 次基底的取值矩陣，且 \(L_1<p\)。所以原方程的矩陣在 \(\mathbb Z_p\) 中可逆，所有保留的 \(X_{b,c}\) 都被 \(p^{2K}\) 整除，證得第一個估計。將它代回 \(P_e\) 的係數可見其分母的 \(p\) 指數至多 \(\max(0,J-2K)\)。加上 \(P_{G_*}\) 的分母至多含一次 \(p\)，即得所求。

另有一個對所有質數都成立的簡單整除式。當 \(r\ge1\)，在指數正交條件取 \(p(k)=(-1)^{r-1}\binom{k-1}{r-1}\)，再乘以 \(M!\)。因 \(p(0)=1\)，\(p\) 在 \(1,\ldots,r-1\) 為零，而且其餘整數節點的值仍為整數，

$$
\frac{M!}{(M-2r)!}\ \bigm|\ a_0 .
$$

**區分兩種消去的有限檢查。** 對原公式與 \(1/4\) 公式重算本原 \(Q\)、每一個 \(P\) 係數及 \(P(1)\)，獨立以最高質數冪公式核對 \(v_p(d)=J\) 與 \(v_p(v)=J\)。取 \(n=24,30,36,44\)，令 \(r\) 最接近滿足 \(r\log r/n=1.394\)。下表中的 \(d/v\) 是對全部質數以整數運算得到的比值。

| \(n\) | \(r\) | 原公式 \(d/v\) | \(1/4\) 公式 \(d/v\) |
|---:|---:|---:|---:|
| 24 | 13 | 1 | 1 |
| 30 | 15 | 1 | 11 |
| 36 | 18 | 13 | 1 |
| 44 | 20 | 19 | 1 |

其中三個非平凡比值各只消去一個質因數，而且都是在 \(v_p(d)<J\) 的較低層發生。合格質數中，這八組沒有出現 \(v_p(d)=J>v_p(v)\)。這些值說明了如何檢查係數階段與取值階段各自的消去。要解決取值後約分，仍需控制較低質數冪與 \(\gcd(A,u)\) 在一般 \(n\) 的變化。

### 葉狀結構的模 \(p\) 迭代與單點取值

沿用 \(L(z)=\log(1-2z)\) 在 \(0\) 為零的分支。取三維代數簇

$$
U=(\mathbb A^1\setminus\{1/2\})\times\mathbb G_m\times\mathbb A^1,
\qquad
r(z)=\frac{1}{z-1/2},
\qquad
D=\partial_z+X\partial_X+r(z)\partial_Y .
$$

向量場 \(D\) 定義一個秩一葉狀結構。從 \((0,1,0)\) 出發的解析葉局部寫成 \((z,e^z,L(z))\)，沿下半平面繞過 \(1/2\) 就經過 \((1,e,i\pi)\)。因此 \(e+\pi\) 是此葉在 \(z=1\) 上的代數座標函數 \(X-iY\) 的值。前節以對數繞行的分支變化證明了這條葉在 \(U\) 裡 Zariski 稠密。

**在每個奇特徵，向量場的 \(p\) 次迭代生成整個切空間。** 在特徵 \(p>2\) 的座標環裡，導子連續作用 \(p\) 次仍是導子。對 \(z,X,Y\) 分別計算得

$$
D^p(z)=0,\qquad D^p(X)=X,\qquad
D^p(Y)=\partial_z^{p-1}r=-r^p .
$$

最後一步用到 \((-1)^{p-1}(p-1)!\equiv-1\pmod p\)。由於 \(D^p\) 在只依賴 \(z\) 的函數上為零，再取 \(p\) 次時對 \(X\) 的值仍是 \(X\)，對 \(Y\) 的值則為零。因此

$$
D^p=X\partial_X-r^p\partial_Y,\qquad D^{p^2}=X\partial_X.
$$

因 \(X,r\) 都可逆，\(D,D^p,D^{p^2}\) 在每一點張成整個切空間。若一個非空約化閉子簇的理想在 \(D\) 下穩定，便也在這三個導子下穩定。在代數閉包上取其光滑點，切空間必含整個 \(U\) 的切空間，故該子簇只能是 \(U\) 本身。秩一葉狀結構的 \(p\)-曲率是 \(D^p\bmod \langle D\rangle\)，在所有這些素數和每一點都非零。因此這個模型在出發點就不滿足 Bost 葉代數化定理的模 \(p\) 條件。同樣，在 \(z=0\) 的自然座標中，奇素數的兩個 \(p\)-進級數半徑分別是 \(p^{-1/(p-1)}\)（指數級數）與 \(1\)（對數級數），由 \(v_p(n!)\) 和 \(v_p(n)\) 的成長直接算出。[Bost 的葉代數化定理與 §3.4 的半徑估計](https://numdam.org/item/PMIHES_2001__93__161_0/)

**相同的局部迭代可和有理取值同時出現。** 取二次基底變換 \(z=1+u(u-1)\)，把方程拉回 \(u\) 軸。以 \((u,X,Y)=(0,1,0)\) 為起點，沿實線段走到 \(u=1\)。沿途 \(3/4\le z\le1\)，所以解可寫成 \(X=e^{z-1}\)、\(Y=\log(2z-1)\)，其中對數取實值。終點的 \(X-iY=1\)。拉回向量場可取

$$
\partial_u+(2u-1)\bigl(X\partial_X+r(z)\partial_Y\bigr),
$$

在線段中點仍有定義。在 \(u=0,1\) 附近，因 \(dz/du=\mp1\)（依兩端順序），基底變換在每個奇特徵都是 étale，原來的迭代計算逐字適用於以 \(z\) 為局部座標的向量場。兩端的 \(p\) 次迭代仍張成整個切空間。這個例子說明終點附近的葉狀結構，即使連同所有奇特徵的迭代，也容許葉在該處取得有理值。原題還涉及從哪個起點、沿哪條解析路徑到達該纖維。

**投影到和所在的平面後，最低代數微分階數為二。** 設 \(S(z)=e^z-iL(z)\)，則

$$
S'(z)=e^z-i r(z),\qquad S''(z)-S'(z)=i\bigl(r(z)-r'(z)\bigr).
$$

從 \(S,S'\) 可在 \(\mathbb C(z)\) 上仿射線性恢復 \(e^z,L\)，所以 \(S,S'\) 在 \(\mathbb C(z)\) 上代數獨立。這排除了任何形如 \(P(z,S,S')=0\) 的非零代數一階方程，連同以 \((z,S)\) 為座標直接寫出秩一代數葉狀結構的做法。若反設 \(S(1)\in\mathbb Q\)，投影曲線便通過 \((0,1)\) 和 \((1,S(1))\) 兩個有理點。但這個投影喪失了用一階代數向量場控制解析葉的條件。

GPT‑6.2 Sol 獨立核對了模 \(p\) 迭代、基底變換反例及微分階數。

### 解析子群定理給出的橢圓函數判準

令 \(k=\overline{\mathbb Q}\)，\(G\) 是 \(k\) 上的連通交換代數群。取 \(w,u\in\operatorname{Lie}(G)(k)\)。對仿射形式 \(w+\pi u\)，其群指數取值有以下精確判準：

$$
\exp_G(w+\pi u)\in G(k)
\ \Longleftrightarrow\
\begin{cases}
w=d\phi(1), & \phi:\mathbb G_a\to G,\\
u=\dfrac{i}{n}d\mu(1), & \mu:\mathbb G_m\to G,\quad n\ge1,
\end{cases}
$$

其中 \(\phi,\mu\) 都是 \(k\) 上的代數群同態，微分在單位元取值，\(1\) 表示源頭的一維 Lie 代數標準基底。充分性由群指數對同態的相容性得到。右側成立時，群指數值等於 \(\phi(1)\,\mu(\exp(i\pi/n))\)，其中 \(\exp(i\pi/n)\) 是單位根。

必要性用 Wüstholz 解析子群定理的精細版。考慮 \(G\times\mathbb G_m\times\mathbb G_a\) 的 Lie 代數向量

$$
\xi=(w+\pi u,\,i\pi,\,1)=(w,0,1)+\pi(u,i,0).
$$

若左側成立，\(\xi\) 的群指數值是代數點 \((\exp_G(w+\pi u),-1,1)\)。因 \(1,\pi\) 在 \(k\) 上線性獨立，複化後包含 \(\xi\) 的最小 \(k\)-子空間是由 \((w,0,1),(u,i,0)\) 張成的平面。精細版定理給出一個連通代數子群 \(H\)，其 Lie 代數恰為此平面。[Huber–Wüstholz，定理 6.2](https://arxiv.org/pdf/1805.10104#page=59)

投影 \(H\to\mathbb G_m\times\mathbb G_a\) 在 Lie 代數上是同構，故為滿射且核有限。取兩條座標軸原像的單位連通分量 \(H_m,H_a\)，各是一維連通代數群，分別滿射到 \(\mathbb G_m,\mathbb G_a\)。由一維連通代數群的分類，\(H_m\simeq\mathbb G_m\)，\(H_a\simeq\mathbb G_a\)。在 \(H_a\) 上，投影到加法軸是同構。以其逆同構再投影至 \(G\)，得到微分為 \(w\) 的 \(\phi\)。在 \(H_m\) 上，可選參數使投影到乘法軸為 \(t\mapsto t^n\)，其中 \(n\ge1\)。再投影至 \(G\) 即得 \(\mu\)，其微分為 \(n u/i\)。

**套用到 \(e+\pi\)。** 假設 \(s=e+\pi\in k\)。對 \(a,v\in\operatorname{Lie}(G)(k)\)，以上判準可直接用在

$$
a+ev=(a+sv)-\pi v .
$$

特別是 \(a=0\)、\(v\ne0\) 時，代數取值會迫使 \(sv\) 來自加法群同態、\(v\) 來自乘法群同態。由於 \(s>0\)，兩個同態在 \(G\) 裡的非平凡連通像具有同一條 Lie 直線，因而等於同一個一維子群。然而加法群和乘法群的非平凡像分別為加法群和乘法群，矛盾。故在此反設下，任意此類 \(G,v\) 都有 \(\exp_G(ev)\notin G(k)\)。

若 \(G\) 是 \(k\) 上的橢圓曲線，加法群與乘法群到 \(G\) 的代數群同態都平凡。因此橢圓群對 \(a+ev\) 的限制甚至允許任意代數平移 \(a\)，只需 \(v\ne0\)。具體地，對 \(g_2,g_3\in k\) 且判別式非零的 Weierstrass 模型，若找到 \(\alpha,\beta\in k\)、\(\beta\ne0\) 使 \(\wp(\alpha+\beta e;g_2,g_3)\) 是代數數或為極點，就能推出 \(e+\pi\) 超越。有限值的情形下，\(\wp'\) 也會由 Weierstrass 方程取代數值，極點則對應群的單位元。目前沒有找到符合條件的橢圓函數取值。

### 模參數、週期與準週期的超越次數

令 \(k=\overline{\mathbb Q}\)，\(F\) 為 \(k(e)\) 在 \(\mathbb C\) 裡的相對代數閉包。它在 \(k\) 上的超越次數為一。考慮 Weierstrass 曲線 \(y^2=4x^3-g_2x-g_3\)，其中 \(g_2,g_3\in F\)、判別式非零。取一組週期基底 \((\omega,\omega_2)\)，使 \(\tau=\omega_2/\omega\) 的虛部為正。設 \(q=\exp(2\pi i\tau)\)，以及 \(\eta=\zeta(z+\omega)-\zeta(z)\)，其中 \(\zeta\) 是同一格子的 Weierstrass ζ 函數。

用 Nesterenko 原文的 \(P,Q,R\) 表示正規化的權重 \(2,4,6\) 級數。以完整週期 \(\omega\) 正規化時，

$$
P(q)=\frac{3\omega\eta}{\pi^2},\qquad
Q(q)=\frac34\left(\frac{\omega}{\pi}\right)^4 g_2,\qquad
R(q)=\frac{27}{8}\left(\frac{\omega}{\pi}\right)^6 g_3 .
$$

這三個公式是解析恆等式，適用於這裡的 \(g_2,g_3\)。因 \(q,P(q),Q(q),R(q)\) 至少有三個在 \(k\) 上代數獨立，而它們都在 \(F(\pi,q,\omega,\eta)\) 裡，得到

$$
\operatorname{trdeg}_{F} F(\pi,q,\omega,\eta)\ge2.
$$

如果有一個曲線模型和一組週期基底，使 \(q,\omega,\eta\) 在 \(F\) 上合計至多貢獻一個超越次數，則 \(\pi\) 必須在 \(F(q,\omega,\eta)\) 上超越。這將推出 \(e,\pi\) 代數獨立，因而 \(e+\pi\) 超越。因此只要 \(e,\pi\) 代數相依，特別是 \(e+\pi\) 為代數數時，\(q,\omega,\eta\) 在 \(F\) 上就至少貢獻兩個超越次數，尤其其中任兩個都不能同時屬於 \(F\)。[Nesterenko，定理 1 與推論 3 的公式](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

**複乘曲線上的單一週期已足夠。** 若曲線具複乘，它在 \(F\) 上同構於一條 \(k\) 上的曲線，因其 \(j\) 不變量為代數數。兩個模型的週期格子相差某個 \(c\in F^\times\) 的縮放，週期比及 \(q\) 保持相同。複乘時 \(\tau\) 屬於虛二次乘法域。Nesterenko 的推論 4 給出 \(k\) 上模型的非零週期 \(\omega_0\) 與 \(\pi,q\) 三者代數獨立。若 \(q\in F\)，便可直接得出 \(\pi\) 超越於 \(F\)。若縮放後的週期 \(\omega=c\omega_0\) 屬於 \(F\)，則 \(\omega_0\in F\)，得到同一結論。這兩個充分條件各自就能推出 \(e,\pi\) 代數獨立。[Nesterenko，推論 4](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

這也給出一個扭點判準。若某個非零 \(u\in F\) 經複乘曲線的指數映射給出有限階點，則存在正整數 \(n\) 使 \(nu\) 為非零週期，所以 \(e,\pi\) 代數獨立。同理，若 \(F\) 上的阿貝爾簇在 \(F\) 上同源於複乘橢圓曲線的乘積，Lie 代數中的非零 \(F\)-向量若映到有限階點，可用同源的微分送進該乘積。微分在特徵零是同構，故至少有一個非零分量可套用橢圓曲線判準。

例如對 \(y^2=4x^3-4x\) 的正實完整週期，\(\omega=\Gamma(1/4)^2/\sqrt{8\pi}\)。若能證明 \(\Gamma(1/4)^4/\pi\) 在 \(k(e)\) 上代數，就有 \(\omega^2\in F\)，進而 \(\omega\in F\)，所以足以完成原題。目前沒有得到這條代數關係。[Nesterenko，推論 5 的週期公式](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

**固定 \(q=e^{-1}\) 的另一個判準。** 令 \(\tau_0=i/(2\pi)\)。它是超越數，因此不等價於模函數的兩個橢圓固定點，且 \(\exp(2\pi i\tau_0)=e^{-1}\in F\)。Nesterenko 的推論 1 給出

$$
\operatorname{trdeg}_{k}
k\!\left(e^{-1},\,j(\tau_0),\,\frac{j'(\tau_0)}{\pi},\,\frac{j''(\tau_0)}{\pi^2}\right)\ge3,
$$

其中導數以 \(\tau\) 為變量。若 \(j(\tau_0),j'(\tau_0),j''(\tau_0)\) 在 \(F\) 上合計至多貢獻一個超越次數，則 \(\pi\) 必須超越於它們與 \(F\) 生成的域。特別是三個取值任兩個若可證屬於 \(F\)，就能推出 \(e,\pi\) 代數獨立。這裡的導數以 \(\tau\) 為變量是必要的，因轉成以 \(q\) 為變量時會乘上含 \(\pi\) 的因子。尚無符合這個條件的取值證明。[Nesterenko，推論 1](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

### 有理模變換後的代數參數只可能來自反演

令 \(L=2\pi i\)、\(\tau_0=-1/L=i/(2\pi)\)，所以 \(\exp(L\tau_0)=e^{-1}\)。對有理係數、行列式 \(\Delta=ad-bc>0\) 的分式線性變換 \(\gamma(\tau)=(a\tau+b)/(c\tau+d)\)，設 \(q_\gamma=\exp(L\gamma(\tau_0))\)。這裡包括通常的 \(\mathrm{SL}_2(\mathbb Z)\) 模變換，也包括正行列式的有理變換。

**若 \(c,d\) 都非零，\(q_\gamma\) 無條件超越。** 設 \(k=\overline{\mathbb Q}\)，\(\mathcal L=\{z\in\mathbb C:\exp(z)\in k^\times\}\)，並令 \(\widetilde{\mathcal L}=k+\operatorname{span}_k\mathcal L\)。對任何非零實代數數 \(t\)，定義

$$
u_t=\frac{L}{L-t},\qquad \mu_t=\frac{L^2}{L-t}=L+t u_t .
$$

若 \(\mu_t\in\widetilde{\mathcal L}\)，共軛給出 \(\mu_{-t}\in\widetilde{\mathcal L}\)，因為 \(\overline{\mu_t}=-\mu_{-t}\)。由於 \(L\in\mathcal L\)，\(u_t,u_{-t}\) 也屬於 \(\widetilde{\mathcal L}\)。於是

$$
\begin{pmatrix}
1 & u_t & u_{-t}\\
L & \mu_t & \mu_{-t}
\end{pmatrix}
$$

是由 \((1,L)\) 與 \((1,u_t,u_{-t})\) 的乘積組成，六項都在 \(\widetilde{\mathcal L}\)。兩組因子都在 \(k\) 上線性獨立。對第二組，\(L\) 的超越性會把數值線性關係提升為有理函數恆等式，再看 \(t,-t\) 兩個不同的單極點，便知兩個分式的係數都必為零。這與 Roy 的強六指數定理矛盾，故 \(\mu_t\notin\widetilde{\mathcal L}\)。[Roy 的強六指數定理，見 Diaz 定理 3](https://www.numdam.org/article/JTNB_2007__19_2_373_0.pdf)

取 \(t=c/d\)，可直接算出

$$
L\gamma(\tau_0)=\frac{a}{c}L-\frac{\Delta}{cd}\mu_t .
$$

因此此指數不在 \(\widetilde{\mathcal L}\)，所以 \(q_\gamma\) 超越。這也排除了任意形如 \(q_\gamma^m=\lambda\exp(\alpha)\) 的關係，其中 \(m\) 為非零整數、\(\lambda\in k^\times\)、\(\alpha\in k\)。因為若成立，\(mL\gamma(\tau_0)-\alpha\) 就是 \(\lambda\) 的一個對數。

**平移與反演的情形。** 若 \(c=0\)，則 \(q_\gamma=\exp((b/d)L)\exp(-a/d)\)，前因子是單位根，後因子依 Hermite–Lindemann 定理超越。若 \(d=0\)，則

$$
L\gamma(\tau_0)=\frac{a}{c}L+\frac{\Delta}{c^2}L^2 .
$$

因此 \(q_\gamma\) 是單位根乘上 \(\exp(-4\pi^2)^{\Delta/c^2}\)。非零有理冪保留代數性，所以在整個有理變換族中，存在代數 \(q_\gamma\) 當且僅當 \(\exp(-4\pi^2)\) 為代數數。Waldschmidt 的推論 1 明確給出，若 \(\exp(\pi^2)\) 為代數數，則 \(e,\pi\) 代數獨立。故**若反設 \(e+\pi\) 為代數數，整個有理變換族的 \(q_\gamma\) 都必超越**。反演值的代數性尚未決定，這個取值路線的待證情形縮到了反演。[Waldschmidt，1973，推論 1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/jnt5-1973.pdf#page=2)

同樣的計算可從 \(\tau_r=-r/L\) 出發，其中 \(r>0\) 是實代數數。當 \(cd\ne0\) 時，證明中的 \(t\) 換成 \(cr/d\)，故所有此類 \(q_\gamma\) 都超越。這時唯一可能的代數來源是反演值 \(\exp(-4\pi^2/r)\)。若兩個尺度 \(r_1,r_2\) 都有代數反演值，則 \(r_1/r_2\in\mathbb Q\)。否則第二個值是第一個值的實代數無理次冪，與 Gelfond–Schneider 定理矛盾。

對一般尺度，若反演值為代數數，將 \((x_1,x_2)=(1,L/r)\)、\((y_1,y_2)=(r,L)\) 代入 Waldschmidt 的定理。兩組各自有理線性獨立，第二欄的指數值是 \(1\) 和 \(\exp(L^2/r)\)，均代數。八個數生成的域在 \(k\) 上與 \(k(\pi,\exp(r))\) 相同，所以 \(\pi,\exp(r)\) 代數獨立。有理尺度 \(r\) 時，這就等價於 \(\pi,e\) 代數獨立。[Waldschmidt，1973，主定理](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/jnt5-1973.pdf#page=2)

### 超越次數一的域裡，代數指數值的間距不能重複

令 \(k=\overline{\mathbb Q}\)。取 \(\mathbb C\) 中一個包含 \(k\) 的代數閉域 \(K\)，假設 \(\operatorname{trdeg}_k K=1\)。考慮兩個有理向量空間

$$
A_K=\{a\in K:\exp(a)\in K\},\qquad
\mathcal L_K=\{a\in K:\exp(a)\in k^\times\}.
$$

它們對有理倍數封閉，因為取有理倍數後的指數值在原指數值生成的域上代數。對 \(b\in K\setminus\mathbb Q\)，若有非零 \(a\) 使 \(a,ba\in\mathcal L_K\)，則有精確等式

$$
A_K\cap b^{-1}A_K=\mathbb Q a .
$$

確實，取 \(t\in A_K\cap b^{-1}A_K\)。若 \(t,a\) 有理線性獨立，Waldschmidt–Brownawell 的定理可用於 \((1,b)\) 與 \((t,a)\)。第二欄包含 \(\exp(a),\exp(ba)\) 兩個代數數，第一欄的 \(\exp(t),\exp(bt)\) 又都在 \(K\)。連同兩組因子，定理中的八個數都屬於 \(K\)，卻至少有兩個代數獨立，矛盾。反向包含由指數值對有理倍數的封閉性得到。[Waldschmidt，1973，主定理](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/jnt5-1973.pdf#page=2)

**套用到 \(e\) 的代數閉包。** 令 \(F\) 是 \(k(e)\) 在 \(\mathbb C\) 裡的相對代數閉包。若 \(b\in A_F\setminus\mathbb Q\)，則 \(1\in A_F\cap b^{-1}A_F\)。因此對任何非零 \(a\in F\)，\(\exp(a)\) 和 \(\exp(ba)\) 不能同時為代數數。否則上式會給出 \(1\in\mathbb Q a\)，從而 \(a\) 是非零有理數，與 Hermite–Lindemann 定理矛盾。特別地，兩個屬於 \(F\) 的非零代數數對數相乘，其指數必為超越數。

若反設 \(e+\pi\) 代數，則 \(L=2\pi i\) 屬於 \(F\)。平面 \(V=\mathbb Q+\mathbb Q L\) 包含於 \(A_F\)，而 \(V\cap\mathcal L_F=\mathbb Q L\)，因 \(\exp(r+sL)\) 是 \(\exp(r)\) 乘上單位根。若兩個非零代數數對數 \(\lambda,\mu\in F\) 的比為

$$
\frac{\mu}{\lambda}=\frac{aL+b}{cL+d},
\qquad a,b,c,d\in\mathbb Q,\quad ad-bc\ne0,
$$

則以縮放因子 \(\mu/\lambda\) 套用上式，得 \(cL+d\in\mathbb Q\lambda\)，並且 \(aL+b\in\mathbb Q\mu\)。這兩個數有理線性獨立，卻同屬於一維的 \(V\cap\mathcal L_F\)，矛盾。這排除了有理分式線性變換可作為這類對數之比的情形。

**在整數冪次上的無條件間距限制。** 改取 \(K_\pi\) 為 \(k(\pi)\) 在 \(\mathbb C\) 裡的相對代數閉包，並定義

$$
I=\{n\in\mathbb Z:\exp(L^n)\in K_\pi\},\qquad
J=\{n\in\mathbb Z:\exp(L^n)\in k^\times\}.
$$

若 \(a<b\) 都屬於 \(J\)，取縮放因子 \(L^{b-a}\)。由 \(L^a,L^b\in\mathcal L_{K_\pi}\)，上面的等式給出

$$
A_{K_\pi}\cap L^{-(b-a)}A_{K_\pi}=\mathbb Q L^a .
$$

若 \(n,n+b-a\) 都在 \(I\)，便有 \(L^n\in\mathbb Q L^a\)，而 \(L\) 的超越性迫使 \(n=a\)。所以每一個由 \(J\) 中兩個指標產生的正間距，在 \(I\) 裡恰好出現一次。對任意含 \(M\ge1\) 個元素的有限子集 \(J_0\subseteq J\)，各平移 \(I-a\)（\(a\in J_0\)）去掉 \(0\) 後互不相交。長度 \(N\) 的整數區間裡，\(I\) 的元素數因此至多為 \(1+(N+\operatorname{diam}J_0)/M\)。若 \(J\) 無限，\(I\) 的上 Banach 密度為零。

原題所需的判準來自間距 \(1\)。\(1\in J\) 是因為 \(\exp(L)=1\)，而 \(0\in I\) 當且僅當 \(e=\exp(L^0)\) 在 \(k(\pi)\) 上代數。若能找到任何相鄰的 \(m,m+1\in J\)，由於 \(0\notin J\)，這對指標必異於 \(\{0,1\}\)。間距唯一性立即迫使 \(0\notin I\)，故 \(e,\pi\) 代數獨立。例如 \(m=1\) 的情形只需證明 \(\exp(-4\pi^2)\) 為代數數，這與前節的反演判準一致。\(m=3\) 的單一代數假設 \(\exp(L^3)\in k\) 則使間距 \(2\) 只在 \(\{1,3\}\) 出現。如果 \(e+\pi\) 代數，\(0\in I\)，於是 \(\exp(L^2)\) 和 \(\exp(L^{-1})\) 都不能在 \(k(\pi)\) 上代數。目前還未得到 \(J\) 含相鄰指標的證據。

### 模變換指數值與超越次數一的域

上節的間距唯一性使用了一對代數指數值。即使沒有這個前提，仍有一個統一的維數上界。令 \(K\subset\mathbb C\) 為包含 \(k=\overline{\mathbb Q}\) 的代數閉域，且 \(\operatorname{trdeg}_k K=1\)。仍寫 \(A_K=\{x\in K:\exp(x)\in K\}\)。對 \(b\in K\setminus\mathbb Q\)，則

$$
\dim_{\mathbb Q}(A_K\cap b^{-1}A_K)\le2 .
$$

證明是取兩列因子 \(1,b\)。若交集內有三個有理線性獨立的 \(y_1,y_2,y_3\)，則六個 \(\exp(y_j),\exp(by_j)\) 及五個因子全在 \(K\)。Waldschmidt 講義的定理 2.49(3) 適用於這個 \(2\times3\) 矩陣，因為 \(2\cdot3>2+3\)，且兩組因子各自有理線性獨立。該定理保證這十一個數中有兩個代數獨立，與 \(K\) 的超越次數矛盾。[Waldschmidt，定理 2.49(3)](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AWSLecture2.pdf)

**每個間距無條件至多出現兩次。** 令 \(L=2\pi i\)、\(K_\pi=k(\pi)^{\mathrm{alg}}\)（在 \(\mathbb C\) 中的相對代數閉包），及 \(I=\{n\in\mathbb Z:\exp(L^n)\in K_\pi\}\)。對任意正整數 \(d\)，每一對 \(n,n+d\in I\) 都把 \(L^n\) 放入 \(A_{K_\pi}\cap L^{-d}A_{K_\pi}\)。不同整數次冪的 \(L^n\) 有理線性獨立，因乘上一個足夠高的 \(L\) 冪後，任何關係都會成為超越數 \(L\) 的多項式關係。因此同一個 \(d\) 最多出現兩次。若 \(d\) 來自一對代數指數值，上一節的較強上界仍把次數降為一。

這也給出無條件的區間計數 \( |I\cap [u,u+N)|\le\sqrt{2N}+O(N^{1/4})\)，常數和 \(u\) 無關。設區間中的元素為 \(b_1<\cdots<b_m\)。取 \(1\le h<m\)，看全部 \(b_{i+j}-b_i\)（\(1\le j\le h,\ 1\le i\le m-j\)），共有 \(A=hm-h(h+1)/2\) 個。每個正整數至多出現兩次，故總和至少 \(A^2/4\)。對固定 \(j\)，差的總和是最後 \(j\) 個位置的和減去最前 \(j\) 個位置的和，至多為 \(jN\)。因此 \(A^2/4\le Nh(h+1)/2\)，亦即 \(m\le\sqrt{2N(1+1/h)}+(h+1)/2\)。取 \(h=\lfloor N^{1/4}\rfloor\) 即得所述估計，若 \(m\le h\) 則直接成立。

**帶有分母 \(c\tau+d\) 的有理模變換。** 固定非零有理數 \(t\)，沿用

$$
u_t=\frac{L}{L-t},\qquad \mu_t=L u_t=L+t u_t .
$$

若 \(\exp(\mu_t)\in K_\pi\)，則 \(u_t\in A_{K_\pi}\cap L^{-1}A_{K_\pi}\)。因為 \(\exp(L)=1\)，且 \(\exp(u_t)^t=\exp(tu_t)\) 依指數選定的有理次冪在 \(K_\pi\) 中。域 \(K_\pi\) 對複共軛封閉，而 \(\overline{u_t}=u_{-t}\)、\(\overline L=-L\)，故 \(u_{-t}\) 也在同一交集。兩個分式的極點互異，因此和 \(1\) 一起有理線性獨立。同理，對 \(s>0\) 且 \(s\ne |t|\)，\(u_s,u_t,u_{-t}\) 有理線性獨立。由交集維數上界，得到兩個結論。

- 至多有一個正有理 \(t\) 使 \(\exp(\mu_t)\in K_\pi\)。
- 如果存在任何非零有理 \(t\) 使 \(\exp(\mu_t)\in K_\pi\)，則 \(e\notin K_\pi\)。因為 \(e\in K_\pi\) 會使 \(1\) 也進入同一交集。這會推出 \(e,\pi\) 代數獨立。

因此若 \(e,\pi\) 代數相依，對任何 \(\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\mathrm{GL}_2^+(\mathbb Q)\) 且 \(cd\ne0\)，\(q_\gamma=\exp(L\gamma(-1/L))\) 都超越於 \(k(e)\)。此時 \(k(e)^{\mathrm{alg}}=K_\pi\)，而

$$
L\gamma(-1/L)=\frac{a}{c}L-\frac{ad-bc}{cd}\,\mu_{c/d}.
$$

前一項的指數是單位根，後一項係數為非零有理數，故 \(q_\gamma\in K_\pi\) 和 \(\exp(\mu_{c/d})\in K_\pi\) 等價。也就是說，在這類變換中，只要找到一個 \(q_\gamma\) 在 \(k(\pi)\) 上代數，就足以證出 \(e,\pi\) 代數獨立。現有的模多項式關係作用於 \(j(-1/L)\) 與 \(j(\gamma(-1/L))\)，仍缺少對指數座標 \(q_\gamma\) 的這項代數取值證明。[模多項式與有理模變換](https://arxiv.org/abs/1412.8255)

**平方與倒數可以同時放寬到相對代數性。** 若 \(\exp(L^2)\) 和 \(\exp(1/L)\) 都在 \(K_\pi\)，則 \(e\notin K_\pi\)。否則 \(1,L,L^{-1}\) 都會屬於 \(A_{K_\pi}\cap L^{-1}A_{K_\pi}\)，再次超過維數上界。等價地，

$$
\operatorname{trdeg}_k k\bigl(e,\pi,\exp(L^2),\exp(1/L)\bigr)\ \ge\ 2.
$$

到這一步，兩個指數值都只需在 \(k(\pi)\) 上代數。仍未證明它們同時具有該性質，原題的無理性也仍未證出。

### 實指數值與餘弦值的聯合判準

令 \(L=2\pi i\)、\(K_\pi=k(\pi)^{\mathrm{alg}}\)，仍用 \(W_b=A_{K_\pi}\cap b^{-1}A_{K_\pi}\)。對每個 \(d\in\mathbb Q\)，設

$$
r_d=\frac1{L^2-d},\qquad s_d=Lr_d,\qquad
X_d=\exp\!\left(\frac1{4\pi^2+d}\right),\qquad
Y_d=\cos\!\left(\frac{2\pi}{4\pi^2+d}\right).
$$

分母皆非零，因 \(\pi\) 為超越數。\(r_d\) 為實數，\(s_d\) 為純虛數，而且 \(X_d=\exp(-r_d)\)。\(Y_d\) 是 \(\exp(s_d)\) 與其倒數的平均，因此 \(\exp(s_d)\) 滿足 \(T^2-2Y_dT+1=0\)。由 \(K_\pi\) 的代數閉性，得到

$$
X_d\in K_\pi\ \Longleftrightarrow\ r_d\in A_{K_\pi},\qquad
Y_d\in K_\pi\ \Longleftrightarrow\ s_d\in A_{K_\pi}.
$$

**同一個參數的兩個實值若都在 \(K_\pi\)，則 \(e,\pi\) 代數獨立。** 若反設 \(e\in K_\pi\)，由 \(\exp(L)=1\) 得 \(1\in W_L\)。當 \(X_d,Y_d\in K_\pi\) 時，\(r_d\in W_L\)，因 \(Lr_d=s_d\)。又 \(Ls_d=1+dr_d\)，在反設下其指數也在 \(K_\pi\)，所以 \(s_d\in W_L\)。三個數 \(1,r_d,s_d\) 有理線性獨立，因前兩者是有理線性獨立的實數，第三者是非零純虛數。這與 \(\dim_{\mathbb Q} W_L\le2\) 矛盾。

此判準也可寫為單一複值。對任意非零有理 \(a,b\)，只要證明

$$
\exp\!\left(\frac{a+bL}{L^2-d}\right)\in K_\pi
$$

就足以證明 \(e,\pi\) 代數獨立。將此數與共軛相乘及相除，分別得到 \(\exp(2ar_d)\) 和 \(\exp(2bs_d)\)，故可抽取所需的有理次冪。這包括 \(d=0\) 與負有理數，亦即分母的根不必是一對非零實數。當 \(d=t^2\) 且 \(t\in\mathbb Q^\times\)，上節的 \(\mu_t=L+t+t^3r_{t^2}+t^2s_{t^2}\) 在反設 \(e\in K_\pi\) 下屬於同一類判準。

**跨參數的計數。** 記 \(m\) 為 \(X_d\in K_\pi\) 的有理參數數目，\(n\) 為 \(Y_d\in K_\pi\) 的有理參數數目。兩個集合可以有共同參數。無條件有 \(m\le3,\ n\le2\)，且 \(m\ge1\) 時 \(m+n\le3\)。若 \(e,\pi\) 代數相依，則上界加強為 \(m+n\le2\)。

為證明這些上界，改取乘數 \(b=L^2\)。因 \(L^2s_d=L+ds_d\)，每一個符合條件的 \(s_d\) 都個別在 \(W_{L^2}\)。對符合 \(X_d\) 條件的參數，固定一個 \(d_0\)，則

$$
L^2(r_d-r_{d_0})=dr_d-d_0r_{d_0}
$$

使其餘每個差 \(r_d-r_{d_0}\) 也在 \(W_{L^2}\)。不同 \(d\) 的 \(r_d\) 有理線性獨立，因它們是變數 \(U=L^2\) 的分式 \(1/(U-d)\)，極點互異，且 \(U\) 為超越數。相同理由適用於 \(s_d\)，而兩組又分別為實數與純虛數。因此有限子集給出至少 \(n+\max(0,m-1)\) 個獨立元素。若 \(e\in K_\pi\)，則 \(L^2r_d=1+dr_d\) 讓每個符合條件的 \(r_d\) 都個別進入 \(W_{L^2}\)，可把維數下界提高到 \(m+n\)。結合維數上界便得各項結論。[Waldschmidt，定理 2.49(3)](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AWSLecture2.pdf)

**只加入一個實指數值時，這個矩陣論證的限制。** 若已知 \(e\in K_\pi\)，又只新增一個實指數 \(R\) 及 \(\exp(R)\in K_\pi\)，從 \(1,L,R\) 作有理線性運算與取複共軛，指數都留在 \(V=\operatorname{span}_{\mathbb Q}(1,L,R)\)。任何要用定理 2.49(3) 的 \(2\times3\) 矩陣，若六個乘積都在 \(V\)，則第一列的三個元素必有理線性獨立，故為 \(V\) 的基底。以第二列因子除以第一列因子所得的 \(b\notin\mathbb Q\)，便須滿足 \(bV\subset V\)。有限維性迫使 \(b\) 為代數數。由 \(V\) 成為 \(\mathbb Q(b)\)-向量空間，其維數 \(3\) 又迫使 \([\mathbb Q(b):\mathbb Q]=3\)。因 \(1\in V\)，遂有 \(V=\mathbb Q(b)\)，與 \(L\in V\) 超越矛盾。這說明以現有的有理線性閉性，只添一個實指數值沒有足夠的乘積來使用這個 \(2\times3\) 定理。

例取 \(d=0\)，待證的實值為 \(\exp(1/(4\pi^2))\) 與 \(\cos(1/(2\pi))\) 是否同時在 \(K_\pi\)。目前尚未建立這組取值條件或任何能單獨完成原題的實取值條件。

### 多個實取值的無條件代數獨立性下界

沿用 \(L=2\pi i\)，令 \(U=L^2\)，以及 \(r_d=1/(U-d)\)、\(s_d=Lr_d\)、\(X_d=\exp(-r_d)\)、\(Y_d=(\exp(s_d)+\exp(-s_d))/2\)，其中 \(d\in\mathbb Q\)。對任意 \(N\) 個不同有理參數組成的集合 \(D\)，可得下表的無條件下界。超越次數均取在 \(k=\overline{\mathbb Q}\) 上。

| 取值生成的域 | 超越次數下界 | 適用範圍 |
|---|---:|---:|
| \(k(X_d:d\in D)\) | \(\lfloor(N+1)/4\rfloor\) | \(N\ge4\) |
| \(k(Y_d:d\in D)\) | \(\lfloor(N+2)/4\rfloor\) | \(N\ge3\) |
| \(k(X_d,Y_d:d\in D)\) | \(\lfloor N/2\rfloor\) | \(N\ge2\) |

**驗證 Diaz 定理的技術條件。** 對任意固定的次數上界 \(D_0\)，Mahler 的代數逼近下界可推出 \(|P(\pi)|\ge c H(P)^{-C}\)，其中 \(P\) 是非零整係數多項式、\(\deg P\le D_0\)，而 \(c,C>0\) 僅依 \(D_0\) 而定。具體地，寫 \(P\) 為首項係數乘上各根的一次因子。各根的本原最小多項式在 \(\mathbb Q\) 或 \(\mathbb Q(i)\) 上整除 \(P\)，首項係數的模至多為 \(H(P)\)，其它共軛根亦是 \(P\) 的根。由 Cauchy 根界，最小多項式的高度至多為 \(O_{D_0}(H(P)^{D_0+1})\)。把 Mahler 的固定次數下界用到每個根和 \(\pi\) 的距離，再相乘即可。[Mahler，定理 2、式 (30)](https://carmamaths.org/mahler/docs/119.pdf)

所以，只要一組固定的 \(L\) 的有理函數值在 \(\mathbb Q\) 上線性獨立，它的非零整數線性組合就有 \(\gg H^{-C'}\) 的下界，其中 \(H\) 是係數的最大絕對值。清除固定分母後，這是對多項式在 \(L=2\pi i\) 的取值作估計。實部與虛部除去 \(i\) 後都是 \(\pi\) 的有理係數多項式，至少有一個非零。這比 Diaz 所要求的、對每個 \(\epsilon>0\) 最終都大於 \(\exp(-H^\epsilon)\) 的下界更強。Diaz 定理說，若兩組各自線性獨立的因子分別有 \(p,q\) 個，且均滿足此條件，則在 \(pq>p+q\) 時，所有乘積的指數值生成的域超越次數至少為 \(\lfloor pq/(p+q)\rfloor\)。[Diaz 原論文](https://www.sciencedirect.com/science/article/pii/0022314X89900498) · [Waldschmidt，定義 2.6、定理 2.7](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LN1752-14-2001.pdf)

**用部分分式構造兩組因子。** 將參數分成不交的 \(A,B\)。對 \(a\in A,b\in B\)，有

$$
r_ar_b=\frac{r_a-r_b}{a-b},\qquad
r_as_b=\frac{s_a-s_b}{a-b},\qquad
s_as_b=\frac{a r_a-b r_b}{a-b}.
$$

不同參數的極點互異，所以各組需要的線性獨立性可由極點與奇偶性驗證。三種取值域的構造分別如下。

1. 只考察 \(X_d\) 時，取第一組為 \(1\) 加上全部 \(r_a\)，第二組為全部 \(r_b\)。各乘積的指數值是 \(X_d\) 的有理冪之積，故在其生成域上代數。兩組大小合計為 \(N+1\)，可取最接近的一對。
2. 只考察 \(Y_d\) 時，取第一組為 \(1,U\) 加上全部 \(r_a\)，第二組為全部 \(s_b\)。因 \(Us_b=L+b s_b\) 且 \(\exp(L)=1\)，可以加入 \(U\) 而無須再引入取值。各 \(\exp(s_d)\) 在 \(k(Y_d)\) 上至多二次。兩組大小合計為 \(N+2\)，同樣可取最接近的一對。
3. 同時考察 \(X_d,Y_d\) 時，第一組取 \(1\) 加上每個 \(a\in A\) 的 \(r_a,s_a\)，第二組取每個 \(b\in B\) 的 \(r_b,s_b\)。三種乘積都由上述恆等式涵蓋。兩組大小為 \(2|A|+1\)、\(2|B|\)，可分別取成 \(N,N+1\) 中的奇數、偶數。

將這三組尺寸代入 Diaz 下界即得表中結論。每一欄的下界都隨 \(N\) 增長。例如任取六個不同有理數 \(d\)，對應的六個 \(\cos(2\pi/(4\pi^2+d))\) 至少有兩個代數獨立。整族餘弦值生成的域有無限超越次數。

**使用有理線性指數組合時的尺寸上限。** 在上述構造中，即使允許免費加入 \(\mathbb Q L\)，也無法以同一個 Diaz 尺寸公式得到更大的下界。令 \(V\) 分別為 \(\operatorname{span}_{\mathbb Q}(L,r_d:d\in D)\)、\(\operatorname{span}_{\mathbb Q}(L,s_d:d\in D)\) 或 \(\operatorname{span}_{\mathbb Q}(L,r_d,s_d:d\in D)\)。若 \(p\times q\) 個乘積 \(x_i y_j\) 全在 \(V\)，可換成 \(x_i/x_1\)、\(x_1y_j\) 兩組而保持乘積不變。所有新因子都在 \(\mathbb Q(L)\)，因 \(x_i/x_1=(x_i y_1)/(x_1y_1)\)。用無窮遠估價 \(v_\infty(f)=\deg(\text{分母})-\deg(\text{分子})\)，替兩組的有理線性張成空間各選一組估價互異的基底，得到整數估價集合 \(C,E\)，大小分別為 \(p,q\)。每個 \(C+E\) 中的估價都會出現在 \(V\) 裡，且 \(|C+E|\ge p+q-1\)。後一不等式可由沿有序索引格走一條單調路徑得到，沿路的 \(p+q-1\) 個和嚴格增加。

兩組大小都至少為二時，若取等號，就比較只在一個方格內交換兩步次序的兩條單調路徑。因每條路徑已列出整個和集，兩個中間值必相等。這使 \(C,E\) 的每個相鄰差都相等，故和集是一個等差數列。另一方面，三種 \(V\) 的所有非零元素的估價集合依次是

$$
\{-1,2,4,\ldots,2N\},\qquad
\{-1,1,3,\ldots,2N-1\},\qquad
\{-1,1,2,\ldots,2N\}.
$$

這些集合可將分式通分到 \(\prod_{d\in D}(L^2-d)\) 後，由分子可能的次數直接讀出。第一與第三種集合在 \(N\ge2\) 時都不是等差數列，故 \(p+q\) 分別至多 \(N+1\)、\(2N+1\)。第二種由維數已給出 \(p+q\le N+2\)。在各自的尺寸上限下，以平衡的 \(p,q\) 最大化 \(\lfloor pq/(p+q)\rfloor\)，正好得到表中的數值。

這些下界給出了整族取值之間的代數獨立性。原題的充分條件仍需要某個指定參數的 \(X_d,Y_d\) 同時在 \(k(\pi)\) 上代數，目前仍未找到這樣的參數。

### 平方與倒數指數值的雙取值判準

令 \(k=\overline{\mathbb Q}\)、\(L=2\pi i\)、\(T=\exp(L^2)\)、\(U=\exp(1/L)\)，並令 \(F\) 為 \(k(e)\) 在 \(\mathbb C\) 裡的相對代數閉包。若 \(T=\alpha e^r\)，其中 \(\alpha\in k^\times\)、\(r\in\mathbb Q\)，且 \(U\) 在 \(k(\pi)\) 上代數，則 \(e,\pi\) 代數獨立。當 \(r=0\) 時，無須對 \(U\) 作假設。此判準允許 \(T\) 本身超越，因為 \(r\) 可以非零。

證明時反設 \(e,\pi\) 代數相依，則 \(k(\pi)\subset F\)，所以 \(L,U\in F\)。取 \(B=L-r/L\)。因 \(L\) 超越，\(B\notin\mathbb Q\)，而 \(1,L\) 也有理線性獨立。兩組因子 \((1,B)\)、\((1,L)\) 的乘積取指數後得到

$$
\begin{pmatrix}
e & 1\\
\exp(-r/L) & \alpha
\end{pmatrix}.
$$

第二欄均為代數數，第一欄則在 \(F\)，因 \(\exp(-r/L)\) 是 \(U\) 的一個有理冪。若 \(r=0\)，左下項直接等於 \(1\)。加上四個因子，Waldschmidt 定理所涉及的數都在超越次數一的 \(F\)，矛盾。因此，只要 \(e+\pi\) 為代數數，且 \(T\) 是代數數乘 \(e\) 的有理冪，\(U\) 就必須超越於 \(k(\pi)\) 及 \(k(e)\)。[Waldschmidt，1973，主定理](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/jnt5-1973.pdf#page=2)

另一方向是，若 \(U\) 為代數數且 \(T\) 在 \(k(\pi)\) 上代數，也能推出 \(e,\pi\) 代數獨立。反設兩者相依，採用 \((1,L^{-2})\)、\((L^2,L)\)，取指數後的矩陣是

$$
\begin{pmatrix}
T & 1\\
e & U
\end{pmatrix}.
$$

理由同上。形式上若 \(U=\beta e^s\)，其中 \(\beta\in k^\times\)、\(s\in\mathbb Q\)，取絕對值即得 \(1=|\beta|e^s\)，故 \(s=0\)。所以把 \(U\) 寫成這種乘積，與要求 \(U\) 為代數數等價。尚未確認上述任一組充分條件成立。

**同時逼近估計的版本核對。** 也嘗試把 \(T\) 的前提再放寬為在 \(k(\pi)\) 上代數，並完全去掉 \(U\)。若採用 Waldschmidt 1998 論文的早期網頁版，定理 2 在 \((h_0+\log(Dh_1h_2))\) 上印有平方根。這會讓固定高度時的下界指數為 \(o(D^2)\)，表面上可用 Roy–Waldschmidt 的同時逼近判準直接推出 \((\pi,e,\exp(\pi^2))\) 的超越次數至少為二。

核對作者標為正式版的 PostScript 以及 zbMATH 更正後，正確的下界指數為

$$
C D^2\bigl(h_0+\log(Dh_1h_2)\bigr)
\frac{\sqrt{h_1h_2}}{\log D},
$$

其中 \(D\) 是三個代數逼近數所在數域的次數，\(h_j\) 是以 \(e\) 為下限的對數高度。固定高度時，將指數除以 \(D^2\) 後仍趨向 \(C\sqrt{h_1h_2}\)。若只知道三個逼近數的高度都不超過 \(h\)，再除以 \(h\) 只得到有界，沒有取得 Roy–Waldschmidt 判準所需的趨零。當 \(T\) 本身為代數數時，第三個高度可固定，這才有原推論所需的改進。[Waldschmidt 的正式版索引](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/HRJ.html) · [zbMATH 更正，條目 1011.11049](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/miwZbl.pdf#page=11) · [Roy–Waldschmidt，推論 1.2](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/xq22667638726378.pdf)

### 代數參數上的取值限制

令 $k=\overline{\mathbb Q}$。對 $z\in k\setminus\{0,1/2\}$，設 $w=1-2z$，任取一個對數值 $L$ 使 $e^L=w$。若存在 $c\in k^\times$ 使 $e^z+cL\in k$，稱 $z$ 為下文的例外參數。原題正是問 $z=1$ 在 $c=-i,L=i\pi$ 時是否給出有理值。

**不同例外參數的對數類必線性獨立。** 假設相異的 $z_1,\dots,z_n$ 都是例外，取 $s_j=e^{z_j}+c_jL_j\in k$。若 $\sum_j u_j L_j\in k$ 且 $u_j\in k$，代入 $L_j=(s_j-e^{z_j})/c_j$ 就得到 $\sum_j(u_j/c_j)e^{z_j}\in k$。因 $0,z_1,\dots,z_n$ 互異，Lindemann–Weierstrass 定理迫使每個 $u_j=0$。亦即 $L_1,\dots,L_n$ 在商向量空間 $\mathbb C/k$ 的類線性獨立。[Lindemann–Weierstrass 定理的線性形式與證明](https://arxiv.org/abs/2306.14352)

因此，若把 $w$ 限在某個秩為 $r$ 的有限生成乘法群 $\Gamma\subset k^\times$，全部例外參數至多有 $r+1$ 個。取自由部分生成元 $g_1,\dots,g_r$，各取一個對數 $\ell_1,\dots,\ell_r$，則 $\Gamma$ 中各元素的任意對數都在 $\ell_1,\dots,\ell_r,2\pi i$ 的有理線性張成內。這些對數線性獨立，因指數化任何整係數關係都會在 $\Gamma$ 的自由部分給出關係。Baker 定理進一步保證它們在 $\mathbb C/k$ 的類也線性獨立，所以相應的對數類空間恰為 $r+1$ 維。另若 $w$ 不是根單位，$L,2\pi i$ 在 $\mathbb Q$ 上線性獨立。若同一 $z$ 有兩組係數與分支能給出代數值，相減得到 $(c-c')L-2\pi i\,m c'\in k$，其中 $L'=L+2\pi i m$。Baker 定理迫使 $c=c'$ 且 $m=0$。[Baker 的線性對數定理](https://www.cambridge.org/core/journals/mathematika/article/abs/linear-forms-in-the-logarithms-of-algebraic-numbers-iii/C3A7D8C6F454E237D6A3FBAD8DBD006D)

**圓 $|1-2z|=1$ 上的非實代數點一律排除。** 若此時 $z$ 是例外，取共軛可得 $\bar z$ 也是例外，對應的對數是 $\bar L$。由 $|w|=1$ 得 $\bar L=-L$，與兩個例外點的對數類必獨立矛盾。此排除適用於任意非零代數係數 $c$ 和任意分支。固定原題的 $c=-i$ 後，實軸上的代數點也可以處理。若 $z$ 實且 $w$ 的絕對值既非 $0$ 也非 $1$，則 $e^z-iL$ 的虛部為 $-\log|w|$，由 Hermite–Lindemann 定理是超越數。因此在實軸與此圓的聯集上，$z=0$ 只有 $L=0$ 的平凡值，其餘可能取代數值的參數只剩 $z=1$。在 $z=1$ 的分支值為 $e+(2m+1)\pi$，其中至多一個可能代數，因兩個分支值之差是非零的整數倍 $\pi$。

**若 $e+\pi$ 代數，其他例外的底數在模去根單位後必乘法獨立。** 任取一批不含 $1$ 的例外參數 $z_j$。若其 $w_j=1-2z_j$ 有非平凡整係數乘法關係 $\prod_j w_j^{m_j}$ 是根單位，則 $\sum_j m_jL_j\in\mathbb Q\,i\pi$。假設下，$z=1$ 本身是例外，對數可取 $i\pi$。把它加入便違反上述線性獨立性。因此，若 $\Gamma$ 包含 $-1$，至多只剩 $r$ 個其他例外參數。特別地，若 $z$ 非實且 $w/\bar w$ 是根單位，則在 $e+\pi$ 代數的假設下，$z$ 不能是例外，否則 $z,\bar z$ 會給出一對乘法相依的底數。幾何上這排除了從 $1/2$ 出發、方向角為 $\pi$ 的有理倍數的射線上的非實代數點。

這些限制仍允許 $z=1,L=i\pi,c=-i$ 是唯一例外，尚未排除其值為有理數。

### 歐拉級數的兩側求和

對正實代數數 $a$ 和足夠小的 $\theta>0$，在 $z=1$ 附近考察兩個 Laplace 積分

$$
U_a^\pm(z)=\int_{0}^{\infty e^{\pm i\theta}}\frac{e^{-zt}}{a-t}\,dt.
$$

$1/(a-t)=\sum_{n\ge0}t^n/a^{n+1}$ 在 $0$ 的展開表明，兩者都是同一形式級數 $\sum_{n\ge0}n!/(a^{n+1}z^{n+1})$ 的側向 Borel–Laplace 和。沿下射線向外、沿上射線返回的扇形邊界為逆時針方向。圓弧在半徑趨於無窮時的積分趨零，極點 $t=a$ 的留數是 $-e^{-az}$，因此

$$
U_a^+(z)-U_a^-(z)=2\pi i\,e^{-az}.
$$

令 $\mathbf D_+$ 和 $\mathbf D_-$ 分別為選定上側與下側慣例的算術 Gevrey 求和值環，並令 $R$ 為兩者共同生成的子環。方向 $0$ 上沒有奇點時，兩種慣例都取通常的 Borel–Laplace 和。兩側的積分值在 $z=1$ 分別屬於兩環，因此對每個正實代數數 $a$，$\pi e^{-a}\in R$。Fischler–Rivoal 在 2016 年論文備註 7 指出兩種慣例都各自給出環，兩環的相等性未證。兩環由複共軛交換。2024 年的 $\mathbf E\cap\mathbf D=\overline{\mathbb Q}$ 猜想採固定一側的慣例，所以兩側求和值之差的歸屬需要額外論證。[2016 年論文 §4.3，備註 7](https://rivoal.perso.math.cnrs.fr/articles/mdo.pdf) · [2024 年論文，猜想 1](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

**若 $e+\pi=s$ 是代數數，則 $e^{-1}$ 屬於 $R$。** 取 $a=1$，由 $\pi/e\in R$ 和 $s>0$ 得

$$
e^{-1}=\frac{1+\pi/e}{s}\in R.
$$

$e^{-1}$ 也是超越的 $E$ 函數取值。更一般地，若 $\pi\in\mathbf E$，則所有 $\pi e^{-a}$ 同時屬於 $R\cap\mathbf E$。任取實代數數 $\alpha$，以兩個正實代數數 $a,b$ 滿足 $b-a=\alpha$，便有

$$
e^\alpha=\frac{\pi e^{-a}}{\pi e^{-b}}\in\operatorname{Frac}(R\cap\mathbf E).
$$

對任意多個在 $\mathbb Q$ 上線性獨立的實代數指數，Lindemann–Weierstrass 定理給出其指數值的代數獨立性，故 $\operatorname{Frac}(R\cap\mathbf E)$ 此時有無窮超越次數。原先考慮從 $e^{-1}\notin R$ 或交集的有限超越次數導出矛盾。下一段的無條件構造推翻了這兩個前提。

若能把 $U_1^-(1)$ 另寫成 $\mathbf D_+$ 內的值，就有 $\pi/e\in\mathbf D_+$。屆時只需單側交集猜想，即可由同一公式排除 $s$ 代數。目前已構造的是兩側值之差，尚無所需的單側表示或交集定理。

### 超幾何函數的兩側求和給出指數值

令

$$
g(t)={}_2F_1(1/2,1/2;1;t)=\sum_{n\ge0}\frac{\binom{2n}{n}^{2}}{16^n}t^n,
\qquad
F_\pm(z)=\int_{0}^{\infty e^{\pm i\theta}}e^{-zt}g(t)\,dt .
$$

這裡仍取 $0<\theta<\pi/2$，並在正實軸附近考察 $z$。級數的係數和超幾何方程直接給出 $g$ 是 $G$ 函數。對正實代數數 $a$，代換 $u=at$ 後，$F_\pm(a)$ 及 $F_\pm'(a)$ 分別是 $G$ 核 $g(u/a)/a$ 及 $-u g(u/a)/a^2$ 的對應側向 Laplace 積分，所以都屬於該側的 $\mathbf D_\pm$。[超幾何微分方程](https://dlmf.nist.gov/15.10.E1)

先算出兩個分支的差。Euler 積分表示為

$$
g(t)=\frac1\pi\int_0^1\frac{du}{\sqrt{u(1-u)(1-tu)}} .
$$

當 $t=x>1$ 時，上側與下側在 $u>1/x$ 分別給出相反的虛部。上側減去下側恰為 $(2i/\pi)\int_{1/x}^1 [u(1-u)(xu-1)]^{-1/2}du$。置 $u=(1+(x-1)v)/x$，就得到 $2i\,g(1-x)$。因此把 Laplace 積分的路徑移到割線兩側，可得

$$
F_+(z)-F_-(z)=2i\,e^{-z}J(z),\qquad
J(z)=\int_0^\infty e^{-zt}g(-t)\,dt .
$$

$g$ 在 $1$ 只有對數奇點，繞開 $1$ 的小圓弧積分趨零。大圓弧上的 $g$ 至多按多項式增長，乘上 $e^{-zt}$ 後的積分也趨零。[Euler 積分表示](https://dlmf.nist.gov/15.6.E1) · [$t=1$ 的展開](https://dlmf.nist.gov/15.8.E10)

超幾何方程可寫為 $(t(1-t)g'(t))'=g(t)/4$。對這一式取 Laplace 變換，兩次分部積分給出

$$
F_\pm''+(1+2/z)F_\pm'+(1/z+1/(4z^2))F_\pm=0.
$$

所以 Wronskian $W(z)=F_+(z)F_-'(z)-F_+'(z)F_-(z)$ 必為 $C e^{-z}z^{-2}$。沿正實軸到無窮遠，$F_+(z)=1/z+O(z^{-2})$、$J(z)=1/z+O(z^{-2})$，且兩者的導數都是 $O(z^{-2})$。把 $F_-=F_+-2i e^{-z}J$ 代入 $W$，得到 $C=2i$。特別地，

$$
e^{-a}=\frac{a^2}{2i}\bigl(F_+(a)F_-'(a)-F_+'(a)F_-(a)\bigr)
\quad\text{對每個正實代數數 }a\text{ 成立}.
$$

右側的四個值都在 $R$，而 $e^{-a}$ 本身屬於 $\mathbf E$。因此 **$R\cap\mathbf E$ 無條件包含每個正實代數數 $a$ 的 $e^{-a}$，且其分式域有無窮超越次數**。這直接排除了上一段的兩個前提。它也給出單側交集猜想的一個後果。若 $\mathbf E\cap\mathbf D_+=\overline{\mathbb Q}$ 成立，則 $\mathbf D_+$ 與 $\mathbf D_-$ 必不相等，因為相等會使上述行列式給出 $e^{-1}\in\mathbf D_+\cap\mathbf E$。個別側向取值是否落在另一個環，仍須各自判定。這個構造未決定 $e+\pi$ 的有理性。

### 有理核的側向求和限制

令 $k=\overline{\mathbb Q}$。對在 $t=0$ 正則的 $B(t)\in k(t)$，令 $L^\pm_B(z)$ 為核 $B$ 的兩個側向 Laplace 和。令 $\mathcal A$ 為 $k[z,z^{-1}]$ 與所有 $L^\pm_B$ 在正實無窮附近以加乘生成的函數代數。這裡只使用有理核，並且生成過程沒有取倒數。

**留數公式控制每個衰減指數的係數。** 對任一有限表達式，可把所有上側路徑變形到同一條小角度射線，並避開非正實極點。上、下兩路徑之差只掃過正實極點。對一個可能為多重的極點 $a>0$，$e^{-zt}B(t)$ 的留數為 $e^{-az}$ 乘以 $k[z]$ 中的多項式，這是將 $e^{-z(t-a)}$ 展開所得到的。由留數定理，

$$
L^-_B(z)-L^+_B(z)=\pi\sum_{a>0} e^{-az}p_a(z),\qquad p_a(z)\in k[z],
$$

其中只有有限個非零項。因子 $2i$ 已吸收到 $p_a$。因此 $\mathcal A$ 中的任一函數都能寫成有限和

$$
\sum_{\lambda\ge0}e^{-\lambda z}H_\lambda(z).
$$

每個 $\lambda$ 都是實代數數，$H_0$ 是由同一側求和值及 Laurent 多項式以代數係數加乘得到的函數。當 $\lambda>0$，$H_\lambda$ 則是這類函數以 $\pi k[\pi]$ 中的係數形成的線性組合。

**這個表示的各指數項可由漸近展開區分。** 同射線上的兩個 Laplace 積分相乘可化為核的卷積。另由分部積分，乘以 $z$ 可寫成核的導數及原點的邊界常數，乘以 $z^{-1}$ 則可與常數核 $1$ 卷積。故每個 $H_\lambda$ 都可寫成多項式加上單一同方向 Laplace 積分，其核在原點解析並沿積分射線延拓。其 Laurent 漸近係數由多項式及核在原點的 Taylor 係數給出。因此，若所有 Laurent 係數為零，該多項式與核都為零，$H_\lambda$ 也為零。若一個有限指數和為零，但有某個 $H_\lambda$ 非零，取其中最小的 $\lambda$ 並除以 $e^{-\lambda z}$。沿正實軸趨於無窮時，這項的首個非零 Laurent 項只能按冪次增減，其餘項卻指數衰減，形成矛盾。

由此得到確切的交集。在下式中，所有和都只取有限項，$\lambda$ 遍歷正實代數數。

$$
\mathcal A\ \cap\ k[\pi,z,z^{-1},e^{-\lambda z}:\lambda>0]
=k[z,z^{-1}]
\sum_{\lambda>0}e^{-\lambda z}\,\pi k[\pi][z,z^{-1}].
$$

由漸近展開唯一性，右側的係數限制是必要的。它們也充分。歐拉核 $1/(a-t)$ 的兩側差給出 $\pi e^{-az}\in\mathcal A$，而對任意 $m\ge1$，取 $a=\lambda/m$ 再作 $m$ 次乘積，就得到 $\pi^m e^{-\lambda z}\in\mathcal A$。因 $\pi$ 超越，$\pi k[\pi]\cap k=\{0\}$，所以 $e^{-z}$ 作為函數無法用這類有理核的兩側求和與代數係數加乘表示。前一段給出 $e^{-z}$ 的超幾何構造使用了非有理核。

此結果若能對 $z=1$ 的相關數值關係建立提升，就能處理原題。若 $S=s\in k$，則 $s e^{-1}-1=\pi e^{-1}$。右側已是歐拉核兩側差的代數倍，而上式排除了相應的函數恆等式 $s e^{-z}-1=\pi e^{-z}$。仍需證明由這條點值關係能推出函數關係。即使單一 Euler 核在同一側與指數函數的數值獨立性，Fischler–Rivoal 的相關結果也以混合函數猜想為前提。[Fischler–Rivoal，定理 4 及其後的 Euler 核例子](https://www.imo.universite-paris-saclay.fr/~stephane.fischler/ssmixte.pdf)

## 十二、同一組級數的實數與 $p$ 進取值

### 反正切級數在兩個完備化中的極限

給定任意有限個奇質數，取其乘積 $P$，令 $a=P/(1+P^2)$，所以實數 $a$ 介於 $0$ 與 $1$，並且對每個選定的 $p$ 都有 $a\in p\mathbb Z_{(p)}$。令 $\alpha=\arctan a$，取最接近 $\pi/\alpha$ 的整數 $m$，定義

$$
\delta=m\alpha-\pi,\qquad b=\tan\delta=\tan(m\alpha).
$$

$|\delta|\le\alpha/2$ 保證 $|b|<1$ 且實數主值 $\arctan b=\delta$。另一方面，$b$ 是 $(1+ia)^m$ 的虛部與實部之比。這個高斯有理數模每個指定的 $p$ 都同餘 $1$，所以 $b$ 也是有理數且 $b\in p\mathbb Z_{(p)}$。因此同一組有理係數級數滿足

$$
m\arctan_\infty(a)-\arctan_\infty(b)=\pi,\qquad
m\arctan_p(a)-\arctan_p(b)=0.
$$

兩邊的反正切都用 $\sum_{n\ge0}(-1)^n x^{2n+1}/(2n+1)$。$p$ 進等式來自

$$
\frac{1+ib}{1-ib}=\left(\frac{1+ia}{1-ia}\right)^{m}
$$

並在 $\mathbb Q_p(i)$ 中對兩邊取 $p$ 進對數。所有對數的引數都在 $1+p\mathcal O_{\mathbb Q_p(i)}$ 內，且此處的對數級數等於 $2i\arctan_p(x)$。例如只取 $p=3$ 時，也可用 $a=3/4$、$m=5$、$b=237/3116$。由 $(4+3i)^5=-3116-237i$ 與 $0<5\arctan(3/4)<5\pi/4$ 可直接判定實數的分支。

### 原題所需的同餘只有模 $p^2$

對奇質數 $p$，有理級數 $\sum_{n\ge0}p^n/n!$ 在實數中取值 $e^p$，在 $\mathbb Q_p$ 中取值 $\exp_p(p)$。若 $e+\pi=s$ 為代數數，則 $(s-\pi)^p=e^p$。在選定的 $p$ 進嵌入下，記代數數 $s$ 的像為 $s_p$。如果這條實數關係能傳到上述兩組級數的 $p$ 進取值，就得到

$$
s_p^p=\exp_p(p).
$$

Mahler 定理給出 $\exp_p(p)$ 超越，因為 $|p|_p<p^{-1/(p-1)}$。但對原題，甚至無須取得精確的 $p$ 進等式。[Mahler 的 $p$ 進指數超越性論文](https://ems.press/books/dms/252/4974)

由 $v_p(n!)\le(n-1)/(p-1)$ 可知 $v_p(p^n/n!)\ge2$（$n\ge2$），所以 $\exp_p(p)\equiv1+p\pmod{p^2}$。因此 $(1+T)^p-\exp_p(p)$ 是 Eisenstein 多項式，若精確等式成立，則 $s_p-1$ 的 $p$ 進估值為 $1/p$。包含它的局部數域的分歧指數必是 $p$ 的倍數。尤其當 $K=\mathbb Q_p(s_p)$ 無分歧時，光有

$$
s_p^p\equiv 1+p\pmod{p^2\mathcal O_K}
$$

就會矛盾。模 $p$ 先推出 $s_p\equiv1\pmod{p\mathcal O_K}$，再由二項式展開得到 $s_p^p\equiv1\pmod{p^2\mathcal O_K}$。對有理候選 $s$，每個奇質數的局部域都是 $\mathbb Q_p$。對代數候選，排除 $\mathbb Q(s)$ 的有限個分歧質數後即可使用同一論證。故只要能把這條特定實數關係傳到某個無分歧奇質數的模 $p^2$ 同餘，便能排除該候選。

### 共同收斂不保證傳遞單點關係

取奇質數 $p$，令 $q=(p-1)/(p+1)$、$x=q^2-1$。有 $|x|_\infty<1$ 與 $|x|_p<1$，所以同一個有理係數二項級數 $\sum_{n\ge0}\binom{1/2}{n}x^n$ 在兩處都收斂。實數值是正平方根 $q$。$p$ 進值則是模 $p$ 同餘 $1$ 的平方根，而 $q\equiv-1\pmod p$，所以該值是 $-q$。從級數減去 $q$ 後，實數值為 $0$，但 $p$ 進值為 $-2q$，甚至模 $p$ 都不為零。

因此已能明確建構原題用的共同級數，也已把局部矛盾降到二階同餘。仍缺少只針對 $(s-\pi)^p=e^p$ 的傳遞理由。兩處收斂本身連一階同餘也不保證。

### 單一反正切與馴分歧下的精確門檻

對 $p\ge5$，令 $\zeta=\exp(2\pi i/p)$，取

$$
a=\frac{\zeta-1}{i(\zeta+1)}=\tan(\pi/p).
$$

因為 $0<a<1$，有 $\arctan_\infty(a)=\pi/p$。在任一 $p$ 進嵌入下，$v_p(\zeta-1)=1/(p-1)$，而 $\zeta+1$ 是單位。因此同一個反正切級數收斂，且 $\arctan_p(a)=\log_p(\zeta)/(2i)=0$。根單位的估值可由 $\Phi_p(1)=p$ 和共軛根同估值直接得到。加入 $i$ 至多給出一個無分歧擴張，因此 $\mathbb Q_p(i,\zeta)$ 的分歧指數為 $p-1$。

也可直接寫出 $a$ 的局部最小多項式。把 $(1+ia)^p=(1-ia)^p$ 展開，除以 $2ia$，得到

$$
\sum_{j=0}^{(p-1)/2}(-1)^j\binom p{2j+1}a^{2j}=0 .
$$

此多項式常數項為 $p$，最高次係數為 $\pm1$，其餘係數都被 $p$ 整除。所以它在 $p$ 處是 Eisenstein 多項式，$\mathbb Q_p(a)$ 本身就是全分歧的 $p-1$ 次擴張。

這個單一反正切的選擇也有精確限制。若 $a$ 的 $p$ 進估值為正，且 $\arctan_\infty(a)$ 是 $\pi$ 的非零有理倍數，其中 $|a|_\infty<1$，則 $(1+ia)/(1-ia)$ 是模極大理想同餘 $1$ 的非平凡根單位。其階數必為 $p^r$，其中 $r\ge1$。由 $\Phi_{p^r}(1)=p$ 得

$$
v_p(a)=\frac{1}{p^{r-1}(p-1)}.
$$

所以單項表示能達到的最大估值是 $1/(p-1)$。若 $r\ge2$，包含該輸入的局部數域已必須有野分歧。

令 $K/\mathbb Q_p$ 為任意有限馴分歧擴張。對每個 $c\in K$，都有

$$
v_p\bigl(c^p-\exp_p(p)\bigr)\le1.
$$

若左側大於 $1$，則 $v_p(c^p-1)=1$，並且剩餘域中 $\overline c=1$。寫 $u=c-1$，則 $v_p(u)>0$。在 $(1+u)^p-1$ 的二項式中，除 $u^p$ 外每項的估值都大於 $1$，故只能有 $p\,v_p(u)=1$。馴分歧擴張的值群不含 $1/p$，矛盾。取 $c=1$ 即達到估值 $1$，所以這個門檻是精確的。對 $K=\mathbb Q_p(i,\zeta)$，若想用同餘表達，模 $p(\zeta-1)$ 已足夠，因為其估值為 $1+1/(p-1)$。這比上一小節的模 $p^2$ 要求更弱。若假設 $s$ 為代數數，可以選擇 $\mathbb Q(s)$ 無分歧的 $p$，則再加入上述圓分輸入仍為馴分歧。

### 指數與對數各自的比較映射

固定嵌入 $\iota_p:k\hookrightarrow\mathbb C_p$。令 $\mathcal L=\{\ell\in\mathbb C:e^\ell\in k^\times\}$，這是 $\mathbb Q$ 向量空間。先在 $\mathcal L$ 定義 $\ell\mapsto\log_p(\iota_p(e^\ell))$，採 $\log_p(p)=0$ 的慣例。Baker 的定理保證 $\mathcal L$ 的有理線性獨立族在加入 $1$ 後仍在 $k$ 上獨立。所以這個映射可按 $\iota_p$ 延伸到 $k+k\mathcal L$ 的加法空間，並固定代數係數的像。在純對數部分，它的核恰為

$$
k\,(2\pi i)+k\,\log p .
$$

先看有理係數的情形。若代數數 $\beta$ 的 $p$ 進對數為零，清除 $v_p(\beta)$ 的分母，再除去對應的 $p$ 的整次方，所得單位是根單位。因此某個 $\beta^N$ 為 $p$ 的整次方，而 $\beta$ 的任一複對數都屬於 $\mathbb Q\,(2\pi i)+\mathbb Q\,\log p$。反向由對數的定義立即成立。取 $\mathcal L$ 除以這個有理核後，獨立的 $p$ 進對數由 Baker–Brumer 定理在代數係數下仍獨立，證得上式。若使用兩個相異質數 $p,q$，則兩個純對數核的交集恰為 $k\,(2\pi i)$。這是因為 $2\pi i,\log p,\log q$ 的有理線性獨立性可由指數化與質因數分解看出，再用 Baker 定理提升至代數係數。[Baker 的線性形式結果](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf) · [Brumer 原論文](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-units-of-algebraic-number-fields/8390DA0413F8229C2961A35604480784)

指數部分也能單獨作比較。令 $H=\{\alpha\in k:|\iota_p(\alpha)|_p<p^{-1/(p-1)}\}$，則 $\alpha\mapsto\exp_p(\iota_p(\alpha))$ 是 $H$ 到 $\mathbb C_p^\times$ 的群同態。可逐級延伸到 $p^{-n}H$。每級商群是 $\mathbb F_p$ 向量空間，選一組基底代表後，對每個代表的 $p$ 倍的像選一個 $p$ 次根，即可定義下一級同態。各級的聯集是 $k$。由複數的 Lindemann–Weierstrass 定理，互異代數指數的指數值在 $k$ 上線性獨立，故任何這樣的延伸都給出 $k[e^\alpha:\alpha\in k]$ 到 $\mathbb C_p$ 的環同態。在奇質數處，$e$ 的像必是 $\exp_p(p)$ 的某個 $p$ 次根。[Lindemann–Weierstrass 定理的線性形式](https://arxiv.org/abs/2306.14352)

若 $e+\pi=s\in k$，則 $e$ 也屬於對數的加法空間，且由 $e=s-\pi$ 會被送到 $\iota_p(s)$。指數比較的像卻是 $\exp_p(p)$ 的 $p$ 次根，依 Mahler 定理為超越數。所以在這個反設下，兩個已定義的比較映射會在同一個 $e$ 上衝突。剩下的問題是建立它們在共同元素上的相容性。對各自空間成立的定理還沒有給出這條跨空間相容性。

### 多個指數值的野分歧不能抵消

令 $p$ 為奇質數，$K/\mathbb Q_p$ 為有限無分歧擴張，$M=K(\mu_p)$，並以 $v_p(p)=1$ 正規化估值。對 $\alpha\in\mathcal O_K$，令 $u_\alpha=\exp_p(p\alpha)$。乘法公式給出一個同態

$$
\mathcal O_K/p\mathcal O_K\longrightarrow M^\times/(M^\times)^p,\qquad
\overline\alpha\longmapsto [u_\alpha].
$$

它是單射。若 $\alpha\in p\mathcal O_K$，則 $u_\alpha=\exp_p(\alpha)^p$。若 $\alpha$ 是單位，則 $u_\alpha\equiv1+p\alpha\pmod{p^2}$。任何滿足 $r^p=u_\alpha$ 的 $r$ 都必有 $v_p(r-1)=1/p$，證法與上一小節的二項式估值相同。因此 $u_\alpha$ 在馴分歧的 $M$ 中沒有 $p$ 次根。

取有限多個 $\alpha_j$ 及任選的根 $r_j^p=u_{\alpha_j}$。令 $W$ 為這些 $\overline\alpha_j$ 在 $\mathcal O_K/p\mathcal O_K$ 中張成的 $\mathbb F_p$ 空間，令 $L=M(r_j:j)$。Kummer 配對將 $\operatorname{Gal}(L/M)$ 識別為 $\operatorname{Hom}(W,\mu_p)$。每個 $p$ 次中間擴張都來自 $W$ 的一條非零直線，因此包含某個 $v_p(r-1)=1/p$ 的根，必有分歧。若 $L/M$ 有非平凡的剩餘域擴張，便會含有一個 $p$ 次無分歧中間擴張，矛盾。故 $L/M$ 全分歧。[Kummer 配對與局部域](https://websites.math.leidenuniv.nl/algebra/localfields.pdf)

對 $c_j\in M$，考察 $y=\sum_j c_jr_j$。同餘類相同的根之比屬於 $M$，因為若 $\alpha_j-\alpha_k\in p\mathcal O_K$，該比值與 $\exp_p(\alpha_j-\alpha_k)$ 只差一個 $p$ 次根單位。把同類項合併後，每個剩下的同餘類 $\nu$ 有一個非零項，並按 Kummer 配對的角色 $\sigma\mapsto\langle\sigma,\nu\rangle$ 變換。這些角色兩兩不同，故其非零項線性獨立。$y$ 的穩定子正是所有非零項的角色之核的交集。因此

$$
[M(y):M]=p^{\,\dim_{\mathbb F_p}\langle\nu:\ \nu\text{ 的合併項非零}\rangle}.
$$

這也是分歧指數。對任何固定的非常數 $\xi=\sum_j c_j e^{\alpha_j}$，其中代數指數 $\alpha_j$ 互異、$c_j\in k^\times$，只需排除有限個質數，就能使係數與指數所在的局部域無分歧，並使所有非零指數及指數差在該處都是單位。此時上一節的每一種指數比較都把 $\xi$ 送到野分歧元素。另一方面，任何固定的代數係數對數線性組合在其對數比較下，對幾乎所有 $p$ 都落在無分歧域。對一個同時有兩種表示的數值，**只要能證明指數比較在某個合適的質數落在馴分歧域，就足以排除非平凡的重合**。這個條件只問分歧，無須證明兩個 $p$ 進像完全相等。

### 有理指數時可精確量出與馴分歧數的距離

若以上 $\alpha_j$ 全為有理數，令 $\chi$ 為上一節的 $p$ 進指數群同態，$r=\chi(1)$。對充分大的 $p$，取 $n_j\in\{0,\ldots,p-1\}$ 代表 $\alpha_j\bmod p$。由 $\alpha_j-n_j\in p\mathbb Z_p$ 得

$$
\chi(\alpha_j)=r^{n_j}\exp_p(\alpha_j-n_j).
$$

所以非常數 $\xi$ 的像可寫成 $P_p(r)$，其中 $P_p(X)=\sum_j \iota_p(c_j)\exp_p(\alpha_j-n_j)X^{n_j}\in K[X]$，且 $\deg P_p<p$。記 $P_p(1+T)=\sum_{\ell=0}^{p-1}C_\ell T^\ell$，以 $\mathbb Q_p^{\mathrm{tame}}$ 表示 $\mathbb Q_p$ 的最大馴分歧擴張。因為 $K$ 無分歧、$v_p(r-1)=1/p$，非零非恆項的估值 $v_p(C_\ell)+\ell/p$ 彼此不同。它們也不可能等於任何馴分歧元素的估值。對所有馴分歧的 $c$，$c-C_0$ 仍馴分歧，因此

$$
\max_{c\in\mathbb Q_p^{\mathrm{tame}}}v_p(P_p(r)-c)
=\min_{\substack{1\le\ell<p\\ C_\ell\ne0}}
\left(v_p(C_\ell)+\frac{\ell}{p}\right).
$$

最大值由 $c=C_0$ 取得。再令 $d$ 為 $\sum_j c_j(e^{\alpha_j z}-1)$ 在 $z=0$ 的消失階。代換 $z=\log(1+T)$ 保持此階，故 $d$ 也是 $\sum_j c_j((1+T)^{\alpha_j}-1)$ 首個非零項的次數。對充分大的 $p$，由 $C_\ell\bmod p$ 可直接讀出 $\sum_j c_j\binom{\alpha_j}{\ell}\bmod p$。因此 $C_1,\ldots,C_{d-1}$ 的估值至少為 $1$，而 $C_d$ 是單位。其餘係數為整數環元素，故上式的最小值恰為 $d/p$，與指數比較選了哪個 $p$ 次根無關。

套用到 $\xi=e$ 時，$d=1$，故所有馴分歧的比較值都無法比估值 $1/p$ 更接近它的指數像。若 $e+\pi=s$ 為代數數，對數側的候選值是 $\iota_p(s)$，對充分大的 $p$ 它是無分歧的。因此只要能證明這兩個像的差有大於 $1/p$ 的估值，就能得到矛盾。

若可以用無窮多個質數，則只需比較剩餘值。任意指數像 $\chi(\alpha)$ 都模極大理想同餘 $1$，因為它的某個 $p$ 冪次落在原來指數級數的收斂域，剩餘值為 $1$。對數側在幾乎所有質數上，所有相關的代數對數引數都是無分歧域的單位。將其提升到主單位後取對數，即知其 $p$ 進對數被 $p$ 整除。故指數和的剩餘值是各係數的和，對數線性組合的剩餘值是其代數常數項。套用到 $e=s-\pi$，若這兩個剩餘值能在無窮多個質數上相等，就會令 $s-1$ 在無窮多個質數上有正估值，迫使 $s=1$，但 $e+\pi>1$。目前尚無理由將原題的實數關係傳到這些剩餘值。

## 十三、Hermite–Padé 多項式在 $e$ 的小值

取正偶數 $m,n$，令 $N=(m+1)(n+1)$。對有理函數 $G(t)=\prod_{j=0}^m(t-j)^{-n-1}$ 作部分分式分解，記 $r_{j,k}$ 為 $(t-j)^{-k}$ 的係數，並定義

$$
R(z)=\sum_{j=0}^m e^{jz}\sum_{k=1}^{n+1}r_{j,k}\frac{z^{k-1}}{(k-1)!}.
$$

在正實軸取 Laplace 逆變換，乘積 $G$ 對應到 $e^{jz}z^n/n!$ 各項的卷積。把卷積變數縮放到單純形，再以整函數的恆等定理延拓，可得

$$
R(z)=\frac{z^{N-1}}{(N-1)!}\,\mathbb E e^{zY},\qquad
Y=\sum_{j=0}^m jU_j,\qquad (U_0,\ldots,U_m)\sim\operatorname{Dirichlet}(n+1,\ldots,n+1).
$$

在 $z=i\pi$，所有指數相位 $e^{jz}$ 都變為 $(-1)^j$。令 $\Lambda_m=\operatorname{lcm}(1,\ldots,m)$、$D=n!(m!)^{n+1}\Lambda_m^n$，並令

$$
Q_{m,n}(X)=D\sum_{j=0}^m(-1)^j\sum_{k=1}^{n+1}r_{j,k}\frac{(iX)^{k-1}}{(k-1)!}.
$$

下面核對這是一個整係數偶多項式，且 $Q_{m,n}(\pi)=DR(i\pi)$。先由 $G(m-t)=(-1)^N G(t)$ 得 $r_{m-j,k}=(-1)^{N-k}r_{j,k}$。因 $N$ 是奇數而 $m$ 是偶數，配對後只剩奇數 $k$，故 $i^{k-1}=\pm1$。計算 $r_{j,k}$ 時，先提出 $\prod_{\ell\ne j}(j-\ell)^{-n-1}$，再從

$$
\prod_{\ell\ne j}\left(1+\frac{u}{j-\ell}\right)^{-n-1}
$$

取 $u^{n+1-k}$ 的係數。提出的因子之分母以 $(j!(m-j)!)^{n+1}$ 清除，後一個係數以 $\Lambda_m^n$ 清除，$n!$ 再清掉 $(k-1)!$。令 $k=n+1$，乘上 $(-1)^j$ 的各項同號且非零，所以 $Q_{m,n}$ 的次數恰為 $n$。

### 取對角線時的高度與取值

假設 $S=s=a/b$ 為固定既約有理數，$b>0$。令 $F_n(X)=b^nQ_{n,n}(s-X)\in\mathbb Z[X]$。在此反設下，$F_n(e)=b^nDR(i\pi)$。由對稱性，$\mathbb E e^{i\pi(Y-m/2)}$ 是實數。Dirichlet 變異數公式給出

$$
\operatorname{Var}(Y)=\frac{m(m+2)}{12(N+1)}.
$$

當 $m=n$，它小於 $1/12$。套用 $\cos x\ge1-x^2/2$，居中的期望介於 $1-\pi^2/24$ 與 $1$，因而非零。由 Stirling 公式與 $\log\Lambda_n=n+o(n)$，得到

$$
\log|F_n(e)|=-n^2\log n+(1+\log\pi)n^2+o(n^2).
$$

對於係數高度 $H(F_n)$，局部乘積在 $|u|=1/2$ 的絕對值至多為 $\exp(O(n\log(m+1)))$，因為各分母的對數總損失至多為 $(n+1)$ 乘上調和和。Cauchy 估計給出同量級的係數上界。清除分母後，$(m!)^{n+1}$ 與每個局部分母相除提供 $\binom mj^{n+1}\le2^{m(n+1)}$。另外平移、乘 $b^n$ 只帶來 $\exp(O_s(n))$ 因子。合併可得

$$
\log H(F_n)\le \log(n!)+n\log\Lambda_n+n(n+1)\log 2+O_s(n\log n).
$$

下界可以用常數項。上述局部乘積是 $\sum_{\ell\ne j} -V_\ell/(j-\ell)$ 的動差生成函數，其中 $V_\ell$ 是彼此獨立、形狀參數 $n+1$ 的 Gamma 變數。因 $n$ 偶，$[u^n]$ 非負。提出因子連同 $(-1)^j$ 在所有 $j$ 同號，因此常數項沒有抵消。在中央 $j=n/2$，局部因子成對給出 $(1-u^2/h^2)^{-n-1}$，取 $h=1$ 便知 $[u^n]\ge1$。故

$$
|F_n(s)|\ge b^n n!\Lambda_n^n\binom{n}{n/2}^{n+1}.
$$

以 $|F_n(s)|\le(n+1)H(F_n)\max(1,|s|)^n$ 換回高度，得 $\log H(F_n)=(1+\log 2+o(1))n^2$。因此這組原始多項式的小值程度精確為

$$
\frac{-\log|F_n(e)|}{\log H(F_n)}
=\left(\frac{1}{1+\log2}+o(1)\right)\log n .
$$

一般的 $e$ 超越性度量在次數 $n$ 時，其高度指數至少處於 $n$ 的量級，且固定次數的漸近下界不能直接套到這個 $n\to\infty$ 的多項式族。以明示的 Mahler 型估計為例，其高度門檻 $\log H\ge s(n)e^{s(n)}$、$s(n)=n(\log n)^2$，也遠超過這裡的 $\log H\asymp n^2$。所以這組小值目前沒有和現有下界衝突。[Matala-aho 與 Seppälä，定理 1.1 與 2.1](https://arxiv.org/abs/1704.01374)

仍可研究係數公因數。若 $g(Q)$ 為 $Q_{n,n}$ 的內容，則 $g(Q)\mid g(F_n)\mid b^{2n}g(Q)$。後一個整除由代換 $b^nF_n(s-X)=b^{2n}Q_{n,n}(X)$ 得到，因為左側是整係數變換。因而內容的首要尺度與未知的 $s$ 無關。若希望僅靠除去內容，把上面的高度指數提高到 $n$ 的量級，至少要有

$$
\log g(Q)\ge (1+\log2+o(1))n^2-O_s(n\log n).
$$

這是從 $\log H(F_n/g)=\log H(F_n)-\log g$ 與 $\log|F_n(e)/g|=\log|F_n(e)|-\log g$ 直接得出的必要條件，其中 $g=g(F_n)$。對 $n=8,16,32$ 的整係數計算，$\log g(Q)/n^2$ 分別約為 $0.29016,0.15006,0.09655$。以下用常數項和最高次係數的比值，直接控制約分後的小值與高度。

### 除盡係數公因數後仍有指數差距

取固定有理數 $s=a/b$，令 $F(X)=b^nQ_{m,n}(s-X)$，$U(X)=F(X)/g(F)$。對偶數 $2\le m\le n$，可無條件證明

$$
\log\bigl(|U(s-\pi)|\,H(U)^n\bigr)
\ \ge\
\left(\log\frac{3\sqrt3\,\pi}{4e}+o_s(1)\right)n^2 .
$$

右側的主項常數為正。若 $s=e+\pi$，左側就是在 $e$ 評估的正規化小值。因此即使把係數公因數全除掉，這組多項式在反設下仍不會小到 $H(U)^{-n}$。

**平移後的高度。** 記 $Q=Q_{m,n}$，$q_k=[X^k]Q$，並令 $A_j=\binom mj^{n+1}$、$a_{j,d}=\mathbb E Z_j^d/d!$，其中 $Z_j=-\sum_{\ell\ne j} V_\ell/(j-\ell)$，$V_\ell$ 是前文的獨立 Gamma 變數。對偶數 $k$，符號一致性給出

$$
\left|\frac{q_k}{q_0}\right|
=\frac{1}{k!}\frac{\sum_j A_j a_{j,n-k}}{\sum_j A_j a_{j,n}} .
$$

取 $Z_j$ 的獨立副本 $Z_j'$。由三角不等式與條件 Jensen 不等式，$\|Z_j\|_n\ge\frac12\|Z_j-Z_j'\|_n\ge\frac12\|V-V'\|_n$，其中最後一步只保留 $|\ell-j|=1$ 的一項，其餘差值獨立且均值為零。$V-V'$ 的動差生成函數是 $(1-u^2)^{-n-1}$，故其 $n$ 階絕對動差至少為 $n!$。所以 $\|Z_j\|_n\ge n/(2e)$。再由 $L^p$ 動差的單調性，對偶數 $0\le k\le n$ 有

$$
\frac{a_{j,n-k}}{a_{j,n}}
\le \frac{n!}{(n-k)!}\|Z_j\|_n^{-k}\le (2e)^k .
$$

因此 $|Q(z)/Q(0)|\le\exp(2e|z|)$，一致於 $m,n$。這一界保證在以 $s$ 為中心的閉單位盤上，$|Q/Q(0)|$ 的最大值有與 $m,n$ 無關的正下界 $c_s$。若 $|s|\le1$，盤內含 $0$。若 $|s|>1$，用以 $s$ 為中心、半徑 $1,|s|,2|s|$ 的 Hadamard 三圓定理。中間圓上的最大值至少為 $1$，外圓上的最大值至多為 $\exp(6e|s|)$，即給出所需下界。

因 $g(F)\le b^n|\operatorname{lc}Q|$，而 $|U(X)|\le(n+1)H(U)$ 對 $|X|\le1$ 成立，可得

$$
H(U)\ge\frac{c_s}{n+1}\frac{|Q(0)|}{|\operatorname{lc}Q|}.
$$

中央 $j=m/2$ 有成對因子 $(1-u^2)^{-n-1}$，故 $a_{m/2,n}\ge\binom{3n/2}{n/2}$。最高次係數的和 $\sum_j A_j$ 至多是中央項的 $m+1$ 倍。所以

$$
H(U)\ge\frac{c_s\,n!}{(n+1)(m+1)}\binom{3n/2}{n/2}.
$$

令 $\kappa=\frac32\log3-\log2$。Stirling 公式給出 $\log H(U)\ge n\log n+(\kappa-1)n-O_s(\log n)$，一致於 $m\le n$。

**和小值合併。** 仍由 $g(F)\le b^n|\operatorname{lc}Q|$，有 $|U(s-\pi)|\ge |Q(\pi)/\operatorname{lc}Q|$。以 $\operatorname{lc}Q$ 歸一化後，$\Lambda_m^n$ 完全約去。前文的餘弦期望在 $m\le n$ 一致大於 $1-\pi^2/24$。由 $\log \sum_j A_j=m(n+1)\log2+O(n\log(m+1))$ 及 Stirling 公式，得到

$$
\log|Q(\pi)/\operatorname{lc}Q|=-mn\log n+mn\log(\pi/2)+O(n\log n).
$$

因此

$$
\log\bigl(|U(s-\pi)|H(U)^n\bigr)
\ \ge\
n(n-m)\log n+mn\log(\pi/2)+(\kappa-1)n^2-O_s(n\log n).
$$

右側對 $m$ 的依賴在充分大的 $n$ 時為遞減，$m\le n$ 中取 $m=n$ 給出首式。相同估計也一致適用於 $m\le2n$，此時餘弦期望的下界換成 $1-\pi^2/12>0$。所以若 $m\le n+\eta n/\log n$，其中固定 $0\le\eta<\log(3\sqrt3\,\pi/(4e))$，下界仍有正的 $n^2$ 主項。

這個結果排除單靠係數約分，讓這族多項式進入 $H^{-n}$ 的區域。更一般的輔助多項式或針對這個結構的更強取值下界，仍未由這一步決定。原題的無理性也尚未證明。

### 零點趨近 $\pi$ 的精確速度

沿正偶數 $m,n\to\infty$，令 $m/n\to\lambda\in(0,\infty)$、$M=m/2$，仍記 $N=(m+1)(n+1)$。上一節的整係數多項式有局部一致極限

$$
\frac{Q_{m,n}(z)}{Q_{m,n}(0)}\longrightarrow\cos(z/2).
$$

要算係數，令 $B(u)=\sum_{j=0}^m A_j\prod_{\ell\ne j}(1+u/(j-\ell))^{-n-1}$，其中 $A_j=\binom mj^{n+1}$。分開正負距離的乘積，用 Gamma 遞推及反射公式可得

$$
B(u)=A_M f(u)^{n+1}\Theta_{m,n}(u),\qquad f(u)=\frac{\pi u}{\sin\pi u},
\qquad
\Theta_{m,n}(u)=\sum_{k=-M}^M
\left[\frac{\Gamma(M+1)^2}{\Gamma(M+1+k+u)\Gamma(M+1-k-u)}\right]^{n+1}.
$$

在 $|u|<1$ 內局部一致地有 $\Theta_{m,n}(u)\to\Theta_\lambda(u)=\sum_{k\in\mathbb Z}\exp(-2(k+u)^2/\lambda)$。對固定 $k$，展開 $\log\Gamma$，用 $\psi'(M+1)=1/M+O(M^{-2})$ 即得逐項極限。為了交換極限與求和，固定 $|u|\le r<1$。在實部，$\log\Gamma$ 的二階導數在相關正實區間至少為 $1/(2M+1+r)$，故 Gamma 比值的 $(n+1)$ 次方受 $\exp(-c(k+\Re u)^2)$ 控制。對虛部用

$$
\frac{\Gamma(t)}{|\Gamma(t+iy)|}\le\exp\left(\frac{y^2}{2}\psi'(t)\right),\qquad t>0,
$$

這由 Gamma 的無窮乘積逐項取對數得到。若 $|k|\le M/2$，兩個 Gamma 引數的實部都為 $M$ 的量級，調整因子在取 $(n+1)$ 次方後仍有界。若 $|k|>M/2$，它至多增加 $\exp(O_r(n))$，仍由高斯衰減吸收。[Gamma 反射與無窮乘積](https://dlmf.nist.gov/5.5) · [Gamma 函數的乘積公式](https://dlmf.nist.gov/5.8)

記 $b_h=[u^h]f(u)^{n+1}\Theta_{m,n}(u)$。在半徑 $\tau=1/2$ 的圓上使用 Cauchy 係數公式。$f$ 的偶次係數皆非負，常數及二次係數皆正，所以圓上只在 $\pm\tau$ 取得最大模。又 $\tau f'(\tau)/f(\tau)=1$，而它對 $\log \tau$ 的導數是 $\sigma^2=\pi^2/4$。因此在 $\tau e^{i\theta}$ 展開時，

$$
\log\frac{f(\tau e^{i\theta})}{f(\tau)}
=i\theta-\frac{\sigma^2\theta^2}{2}+O(\theta^3).
$$

在兩個最大點附近以 $\sqrt n\,\theta$ 縮放，其餘圓弧的貢獻指數衰減。對固定偶數 $h$，兩點同號相加，遂得

$$
b_n\sim \frac{2\pi^n\Theta_\lambda(1/2)}{\sqrt{2\pi n}},\qquad
\frac{b_{n-h}}{b_n}\longrightarrow 2^{-h}.
$$

$Q_{m,n}(z)/Q_{m,n}(0)$ 的第 $h$ 階係數是 $i^h b_{n-h}/(h!b_n)$。前一節的 $(2e)^h/h!$ 一致界允許逐項取極限，給出所述的餘弦。

**到零點的距離。** 前文的 Dirichlet 變數可寫作 $U_j=V_j/\sum_\ell V_\ell$，其中每個 $V_j$ 是 $n+1$ 個獨立單位指數變數的和。將 $Y-M$ 寫成中心化的加權和再除以 $\sum V_j/N$。最大單項權重為 $O(1/n)$，權重平方和為 $m(m+2)/(12N)\to\lambda/12$。展開特徵函數時，三次誤差的總和由最大權重乘上平方和控制，趨於零。再用 $\sum V_j/N\to1$，得到 $Y-M$ 收斂到方差 $\lambda/12$ 的中心常態。因此 $\mathbb E e^{i\pi(Y-M)}\to e^{-\pi^2\lambda/24}>0$，這也將前文的餘弦正性推廣到任意固定的 $\lambda>0$。

局部一致收斂與實係數保證 $\pi$ 附近恰有一個簡單實零點 $\rho_{m,n}$。在這附近，歸一化導數趨近 $-1/2$，故 $\rho_{m,n}-\pi\sim2Q_{m,n}(\pi)/Q_{m,n}(0)$。利用 $m!/\binom mM=(M!)^2$ 與 $i^{N-1}e^{i\pi M}=(-1)^{n/2}$，可得

$$
\rho_{m,n}-\pi\ \sim\
(-1)^{n/2}\frac{\sqrt{2\pi n}\,e^{-\pi^2\lambda/24}}{\Theta_\lambda(1/2)}
\frac{\big((M!)^2\pi^m\big)^{n+1}}{(N-1)!}.
$$

所以這些實代數零點依 $n\bmod 4$ 從兩側逼近 $\pi$，且 $\log|\rho_{m,n}-\pi|=-(\lambda+o(1))n^2\log n$。係數公式還給出 $|Q_{m,n}(0)/\operatorname{lc}Q_{m,n}|\sim n!\,2\pi^n\Theta_\lambda(1/2)/(\sqrt{2\pi n}\,\Theta_\lambda(0))$。在 $m=n$ 時，把它代入前節的本原高度下界，可把正規化小值的不等式常數提高到 $\log(\pi^2/(2e))$。

同一個 $Q_{m,n}$ 在 $3\pi$ 附近也有唯一簡單實零點 $\rho^{(3)}_{m,n}$。因 $e^{3ij\pi}=(-1)^j$，上述取值與導數推導仍適用，兩個根的誤差絕對值之比等價於 $3^{N-1}\exp(-8\pi^2\lambda/24)$。所以 $\alpha=\rho_{m,n}$ 與 $\beta=\rho^{(3)}_{m,n}/3$ 最終是相異的代數數，且 $-\log|\alpha-\beta|=(\lambda+o(1))n^2\log n$。設兩者的次數分別為 $d_\alpha,d_\beta$。設 $h$ 為絕對對數 Weil 高度。由兩個零點的最小多項式都是 $Q_{m,n}$ 的因子，得 $h(\alpha)\le C_\lambda n^2/d_\alpha$、$h(\beta)\le C_\lambda n^2/d_\beta+\log3$。以 $h(\alpha-\beta)\le h(\alpha)+h(\beta)+\log2$ 及 $-\log|\alpha-\beta|\le d_\alpha d_\beta h(\alpha-\beta)$，可知 $d_\alpha+d_\beta\gg_\lambda\log n$。因此不須有理和反設，也能證明這兩個零點中至少有一個的次數達對數量級。

**有理和會迫使零點的代數次數增長。** 若 $S=s\in\mathbb Q$，則 $\alpha=s-\rho_{m,n}$ 同速逼近 $e$。其本原最小多項式 $P$ 整除 $b^nQ_{m,n}(s-X)$。由 Mahler 度量的乘法性及係數界，$H(P)\le\exp(C_{s,\lambda}n^2)$。例如，對整係數因子 $P\mid F$，有 $H(P)\le 2^{\deg P}M(P)\le 2^{\deg P}M(F)\le 2^{\deg P}(\deg F+1)H(F)$。

對任意固定 $0<\epsilon<2$，令 $d_n=\lfloor(2-\epsilon)\log n/(\log\log n)^2\rfloor$。若 $\deg P\le d_n$，用 Matala-aho 與 Seppälä 的明示下界，以零係數將次數參數補到 $d_n$，並取 $H=\exp(Cn^2)$。其門檻 $\log H\ge s(d_n)e^{s(d_n)}$ 成立，因 $s(d_n)=d_n(\log d_n)^2=(2-\epsilon+o(1))\log n$。下界的高度指數為 $O(d_n+d_n^2\log d_n/\log\log H)=o(\log n)$，給出 $\log|P(e)|\ge -o(n^2\log n)$。但由 $P(\alpha)=0$、根距離及導數上界，$\log|P(e)|\le-(\lambda+o(1))n^2\log n$，矛盾。所以有理和反設會迫使 $\deg\rho_{m,n}>d_n$。目前沒有與這個必要條件衝突的零點次數上界，原題仍未決定。[Matala-aho 與 Seppälä，定理 1.1](https://arxiv.org/abs/1704.01374)

### 多個近重合零點限制了本原高度

固定 $0<a<b<\infty$ 和 $0<\gamma<1/2$。以下在偶數 $m,n$ 且 $a\le m/n\le b$ 的範圍內一致成立。記 $Q^*_{m,n}$ 為 $Q_{m,n}$ 除盡內容所得的本原多項式。存在 $c>0$，使對每個充分大的偶數 $n$，**至多一個 $m$ 滿足 $\log H(Q^*_{m,n})\le c n^{1+\gamma}\log n$**。

**可同時追蹤的零點。** 前文 Cauchy 公式的係數比也可寫為

$$
\frac{Q_{m,n}(z)}{Q_{m,n}(0)}
=\frac{[u^n]f(u)^{n+1}\Theta_{m,n}(u)e^{izu}}
{[u^n]f(u)^{n+1}\Theta_{m,n}(u)}.
$$

它在 $|\Re z|\le C n^\gamma$、$|\Im z|\le2$ 一致等於 $\cos(z/2)+o(1)$，其中 $C$ 可取任何固定正數。證明沿用半徑 $1/2$ 的鞍點，選 $\gamma<\beta<1/2$。在兩個鞍點各自的角窗 $|\theta|\le n^{-\beta}$，新增因子一致等於 $e^{\pm iz/2}(1+o(1))$。在窗外靠近鞍點處，衰減 $\exp(-c_0n\theta^2)$ 足以吸收新增因子的 $\exp(O(n^\gamma|\theta|))$，因 $\gamma+\beta<1$。更遠的圓弧仍指數衰減。前文的 Gamma 比值估計也一致於 $m/n\in[a,b]$，使 $\Theta_{m,n}(1/2)$ 有統一的正上下界。

因此對每個正奇數 $k$ 且 $k\pi\le n^\gamma$，在 $k\pi$ 附近互不相交的固定小複圓盤裡，Rouché 定理給出恰一個簡單實零點 $\rho_{m,k}$。記號中省略了共同的 $n$。歸一化導數在根附近一致等於 $-\tfrac12(-1)^{(k-1)/2}+o(1)$，故根位移的絕對值一致等價於 $2|Q_{m,n}(k\pi)/Q_{m,n}(0)|$。

**取值的相對誤差。** 在相同的 $x$ 範圍內，Dirichlet 特徵函數有一致估計

$$
\Phi(x)=\mathbb E e^{ix(Y-M)}
=(1+o(1))e^{-\sigma^2 x^2/2},\qquad
\sigma^2=\frac{m(m+2)}{12N}.
$$

令 $E_i$ 為 $N$ 個獨立單位指數變數，索引 $i$ 分組到 $j=0,\dots,m$，每組有 $n+1$ 項。置 $a_i=(j-M)/N$、$W=\sum E_i$、$B=(W-N)/\sqrt N$、$T=\sum a_i(E_i-1)$。則 $T=(W/N)(Y-M)$，且 $Y$ 與 $W$ 獨立。設 $\psi(x,y)=\mathbb E e^{i(xT+yB)}$。對 $B$ 的加權密度作 Fourier 反演，在 $B=0$ 取值可得 $\Phi(x)=\int_{\mathbb R}\psi(x,y)\,dy/\int_{\mathbb R}\psi(0,y)\,dy$。理由是加權密度為 $f_B(v)\Phi(x(1+v/\sqrt N))$，在 $v=0$ 連續，且其 Fourier 變換可積。

寫 $w_i=xa_i+y/\sqrt N$。有 $\psi=\prod_i e^{-iw_i}/(1-iw_i)$，且

$$
\sum_i w_i^2=\sigma^2 x^2+y^2,\qquad
\sum_i w_i^3=\frac{3\sigma^2 x^2y+y^3}{\sqrt N}.
$$

在 $|x|\le Cn^\gamma,\ |y|\le L n^\gamma$，四次餘項總和為 $O(n^{4\gamma-2})=o(1)$，所以模長一致為 $(1+o(1))e^{-(\sigma^2x^2+y^2)/2}$。在 $|y|\le\log n$，三次和也趨於零，因此 $\psi$ 本身有同樣漸近式。中間區間 $\log n<|y|\le Ln^\gamma$ 的積分可由這個模長估計忽略。若 $L$ 固定取得足夠大，剩下的尾部有 $|w_i|\ge |y|/(2\sqrt N)$，所以 $|\psi|\le(1+y^2/(4N))^{-N/2}$。分別在 $|y|\le2\sqrt N$ 及其外積分，可得尾部比 $e^{-\sigma^2x^2/2}$ 還小。這證明相對漸近式，特別是相關的 $\Phi(k\pi)$ 最終都為正。

於是根位移的主要階乘因子為

$$
E_m(k)=
\frac{\big((M!)^2\pi^m\big)^{n+1} k^{N-1}}{(N-1)!}.
$$

其餘因子的對數在上述範圍內為 $O(n^{2\gamma}+\log n)$。相鄰的 $m$ 與 $m+2$ 滿足

$$
\frac{E_{m+2}(k)}{E_m(k)}
=\frac{((M+1)\pi k)^{2(n+1)}}{\prod_{j=0}^{2(n+1)-1}(N+j)}
\le (C_1k/n)^{2(n+1)}.
$$

因此在每個圓盤內，$|\rho_{m,k}-k\pi|$ 隨偶數 $m$ 嚴格縮小，零點彼此相異。Stirling 公式又給出

$$
|\rho_{m,k}-k\pi|
\le\exp\bigl(-(a(1-\gamma)+o(1))n^2\log n\bigr).
$$

**結式的整數下界。** 取同一個 $n$ 的不同 $m_1,m_2$。先從兩個本原多項式除去公因式，得到互質的整係數因子 $P_1,P_2$。每個選中的圓盤內兩邊各只有一個零點且互異，故所選零點都保留。結式是非零整數，絕對值至少 $1$。按零點乘積寫出結式，保留約 $n^\gamma/(2\pi)$ 對極近零點的距離，對其他差值用 $|\alpha-\beta|\le2\max(1,|\alpha|)\max(1,|\beta|)$。若 $M(P)$ 表示 Mahler 度量，就得到

$$
0\le\log|\operatorname{Res}(P_1,P_2)|
\le n(\log M(P_1)+\log M(P_2))+n^2\log2-c_2 n^{2+\gamma}\log n
$$

對某個 $c_2>0$ 成立。整係數因子的 Mahler 度量至少為 $1$，而 $M(P)\le(\deg P+1)H(P)$，故兩個原本原多項式的對數高度之和至少為 $c_3 n^{1+\gamma}\log n$。選 $c<c_3/2$ 就證得首段的限制。[整係數多項式的結式與零點乘積](https://eprints.whiterose.ac.uk/id/eprint/99522/1/1_s2.0_S0001870816305102_main.pdf)

**原題的後果。** 對固定有理 $s=a_s/b_s$，令 $U_{m,n}$ 為 $b_s^nQ_{m,n}(s-X)$ 的本原多項式。平移前後的對數本原高度只差 $O_s(n+\log n)$，由兩個方向的整係數代換與 $g(Q)\mid g(F)\mid b_s^{2n}g(Q)$ 得到。另一方面，固定 $k=1$ 的取值估計及 $|U_{m,n}(s-\pi)|\ge|Q_{m,n}(\pi)/\operatorname{lc}Q_{m,n}|$ 給出 $-\log|U_{m,n}(s-\pi)|=O_{a,b}(n^2\log n)$ 的上界。於是若 $s=e+\pi$，在每個充分大的偶數 $n$，除至多一個 $m$ 外，此族的取值指數滿足 $-\log|U_{m,n}(e)|/\log H(U_{m,n})=O_{a,b,s,\gamma}(n^{1-\gamma})$ 的上界，達不到次數 $n$ 的尺度。單一可能例外仍待處理，無理性尚未證出。

### 用 $Q(X)$ 與 $Q(3X)$ 消去高度例外

固定有理數 $s=a_s/b_s$，以 $U_{m,n}$ 表示 $b_s^nQ_{m,n}(s-X)$ 的本原多項式。下述結果涵蓋所有正偶數 $m$。當偶數 $n$ 充分大時，

$$
|U_{m,n}(s-\pi)|>H(U_{m,n})^{-n}.
$$

對 $m\le n$，這是前面的內容障礙。以下對所有 $m\ge n$ 一致證明更強的估計

$$
\log H(Q^*_{m,n})\gg m\sqrt n\log n,\qquad
\frac{-\log|U_{m,n}(s-\pi)|}{\log H(U_{m,n})}\ll_s\sqrt n.
$$

**把餘弦近似推到 $\sqrt n$。** 前文的 Gamma 和 $\Theta_{m,n}$ 可在 $m\ge n$ 時統一正規化。對任何固定 $r<1$，在 $|u|\le r$、$|k|\le M/2$，Gamma 比值的 $(n+1)$ 次方受 $\exp(-c_0 nk^2/m+O_r(n/m))$ 控制。其餘 $k$ 受 $\exp(-c_1nm+O_r(n))$ 控制。因此 $\sup_{|u|\le r}|\Theta_{m,n}(u)|\ll_r\sqrt{m/n}$。反向在 $u=1/2$ 取 $|k|\le\sqrt{m/n}$，由 $\psi'(t)\ll1/m$ 可知其中每項都有統一的正下界，故 $\Theta_{m,n}(1/2)\gg\sqrt{m/n}$。取 $r>1/2$ 再用 Cauchy 導數估計，就能以 $\Theta_{m,n}(1/2)$ 正規化原來的鞍點積分。

在 Cauchy 圓的兩個鞍點，令 $u=\pm\frac12 e^{iv/\sqrt n}$。對 $|v|\le\log n$，若 $|\Re z|\le C\sqrt n$、$|\Im z|\le2$，新增因子 $e^{izu}$ 一致等於

$$
e^{\pm iz/2}\exp\!\left(\mp\frac{zv}{2\sqrt n}\right)(1+o(1)).
$$

原有高斯因子的方差參數是 $\pi^2/4$。對 $v$ 積分後，兩個鞍點都多出 $\exp(z^2/(2\pi^2 n))$。窗外的近鞍點積分受 $\exp(-c_2v^2+C_2|v|)$ 控制，遠處仍指數衰減。於是

$$
\frac{Q_{m,n}(z)}{Q_{m,n}(0)}
=\exp\!\left(\frac{z^2}{2\pi^2n}\right)\cos(z/2)+o(1)
$$

在這個矩形上且對所有 $m\ge n$ 一致成立。Rouché 定理和導數估計給出約 $\sqrt n$ 個簡單實零點，分別位於 $k\pi$ 的不相交小圓盤，其中 $k$ 為正奇數且 $k\pi\le\sqrt n$。近似式的導數在這些零點的絕對值一致有正下界，符號同 $\cos(z/2)$ 的相應導數。

**Dirichlet 特徵函數對任意 $m$ 都保持正性。** 沿用前文 Fourier 表示的 $a_i=(j-M)/N$。令 $u_i=xa_i$，$\delta=\max_i|u_i|$。取 $|x|\le C\sqrt n$ 時，$\delta=O(n^{-1/2})$，與 $m$ 無關。把 Fourier 反演變數換成 $t=1-iy/\sqrt N$，可將 $\Phi(x)$ 寫成 $I_x/I_0$，其中

$$
I_x=\frac1{2\pi i}\int_{\Re t=1}J_x(t)\,dt,\qquad
J_x(t)=e^{N(t-1)}\prod_i(t-iu_i)^{-1}.
$$

向左移線到 $h\in[1/2,1]$，選 $h$ 使 $N^{-1}\sum_i h/(h^2+u_i^2)=1$。由對稱 $\{u_i\}=\{-u_i\}$，這消去全部一次項。在該區間左式嚴格遞減，且兩端夾住 $1$，所以解唯一。並有 $h-1=O(\delta^2)$，以及 $\kappa_x=N^{-1}\sum_i(h-iu_i)^{-2}=1+O(\delta^2)>0$。移線同在正實部半平面內，沒有掃過極點。令 $t=h+iv/\sqrt N$，在中央得到

$$
\log\!\frac{J_x(h+iv/\sqrt N)}{J_x(h)}
=-\frac{\kappa_xv^2}{2}+O(|v|^3/\sqrt N).
$$

尾部可將 $u$ 與 $-u$ 配對。當 $t=h+iy$，這對分母的模平方為 $(h^2+u^2)^2+2(h^2-u^2)y^2+y^4$，故

$$
\left|\frac{J_x(h+iy)}{J_x(h)}\right|\le(1+c_3y^2)^{-N/2}.
$$

中央高斯積分和這個尾界給出 $\Phi(x)=(1+o(1))J_x(h)/\sqrt{\kappa_x}>0$。其中 $J_x(h)$ 是正實數，且

$$
\log J_x(h)=N(h-1-\log h)-\frac12\sum_i\log(1+u_i^2/h^2).
$$

因此 $|\log\Phi(x)|=O((m/n)x^2)+o(1)$。此證法的相對誤差來自移線後的鞍點，所以即使 $m/n$ 無界，仍不會把很小的特徵函數值淹沒在絕對誤差裡。

**同一個多項式的零點配對。** 在正奇數 $k$ 及 $k\pi\le\sqrt n$ 的範圍，前文的整係數公式仍給出 $Q_{m,n}(k\pi)/Q_{m,n}(0)$ 的符號為 $(-1)^{n/2}$。配合導數的符號可知

$$
\operatorname{sgn}(\rho_{m,k}-k\pi)=(-1)^{n/2+(k-1)/2}.
$$

Stirling 公式給出上一節階乘因子的對數 $-m(n+1)\log(2(n+1)/(\pi k))+O(n\log(nm))$。其餘因子只貢獻 $O(m+\log(nm))$，故所有相關零點的距離都有 $|\rho_{m,k}-k\pi|\le\exp(-c_4mn\log n)$。這裡的常數對 $m\ge n$ 一致。

令 $P=Q^*_{m,n}$，對每個正奇數 $k$ 且 $3k\pi\le\sqrt n$，在 $k\pi$ 配對 $P(X)$ 的零點 $\rho_{m,k}$ 與 $P(3X)$ 的零點 $\rho_{m,3k}/3$。符號指數相差 $k$，故兩根分居 $k\pi$ 兩側。把原來的圓盤半徑縮至三分之一後，兩個多項式各在盤內恰有一根，除去公因式時不會移除這些根。用上節的非零整數結式和約 $\sqrt n$ 對距離，得到

$$
\log M(P)+\log M(P(3X))\gg m\sqrt n\log n .
$$

但 $M(P(3X))=|\operatorname{lc}P|\prod_j\max(3,|\rho_j|)\le3^nM(P)$。所以同一個 $P$ 已必須有上面所述的高度，無須另一個 $m$。平移到 $U_{m,n}$ 仍只損 $O_s(n+\log n)$。固定 $k=1$ 的取值公式和 $\Phi(\pi)$ 的對數界則給出 $-\log|U_{m,n}(s-\pi)|\le-\log|Q_{m,n}(\pi)/\operatorname{lc}Q_{m,n}|\ll mn\log n$。兩式相除即得 $O_s(\sqrt n)$ 的取值指數上界。

若 $e+\pi=s$ 有理，以上就排除這整族 Hermite–Padé 多項式在 $e$ 達到 $H^{-n}$ 的可能。這消除了上一節留出的例外，也涵蓋無界的 $m/n$。原題的無理性仍未由此證明。

## 十四、指數多項式的零點與切比雪夫曲線

### 在 $\pi$ 的一類消失理想可無條件算出

令 $k=\overline{\mathbb Q}$、$K=k(\Gamma(1/4))$。固定正整數 $N$，取相位都在 $(\mathbb Z+i\mathbb Z)/N$ 的指數多項式，係數可取 $K[X]$。令 $Z=\exp(X/N)$、$W=\exp(iX/N)$，則這個函數環同構於 $K[X,Z^{\pm1},W^{\pm1}]$。這是因為不同 Laurent 單項式給出不同相位，沿避開有限個等實部方向的射線，最大相位支配任何非零的多項式係數關係。

Nesterenko 定理給出 $\pi,e^\pi,\Gamma(1/4)$ 代數獨立。因此 $\pi$ 與 $e^{\pi/N}$ 在 $K$ 上仍代數獨立。評估於 $X=\pi$ 時，$W$ 取代數值 $\zeta=e^{i\pi/N}$，而其餘兩個變數未產生多項式關係。因此取值同態的核恰為

$$
(W-\zeta).
$$

由於 $W-\zeta$ 在 $\pi$ 有單零點，任何非零函數在 $\pi$ 的解析零點重數，恰等於它被這個因子整除的最高次數。這是 Fischler–Rivoal 關於 $\pi$ 零點的 Schanuel 條件性定理，在相位限於 $\mathbb Q+i\mathbb Q$ 時的無條件特例。上述主理想表述是在每個固定分母 $N$ 的環裡成立。[Nesterenko，推論 5](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf) · [Fischler–Rivoal，定理 1.8](https://arxiv.org/abs/2503.20345)

若只用代數係數，Nesterenko 的推論 6 還允許把實相位方向 $1$ 換成任意 $\sqrt D$，其中 $D$ 是正整數。證法相同，只把 $Z$ 換成 $\exp(\sqrt D\,X/N)$，並用 $\pi$ 與 $e^{\pi\sqrt D}$ 的代數獨立性。[Nesterenko，推論 6](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

### 若和有理，餘弦值的次數恰等於分母

令 $u=\cos1$、$v=\cos e$。若 $S=p/q\in\mathbb Q$，其中 $p,q>0$ 且互質，取 $t=\exp(i/q)$。因 $e=p/q-\pi$，有

$$
u=\frac{t^q+t^{-q}}2,\qquad
v=-\frac{t^p+t^{-p}}2.
$$

由 Lindemann–Weierstrass 定理，$e,t$ 代數獨立。故 $k(e,t)$ 可在 $k(e)$ 上當作有理函數域，$k(e,t)/k(e,u)$ 的自同構就是

$$
t\longmapsto\zeta_q^j t,\qquad
t\longmapsto\zeta_q^j/t,\qquad j=0,\ldots,q-1.
$$

它們一共有 $2q$ 個，而 $t$ 滿足 $t^{2q}-2ut^q+1=0$，所以已列出整個伽羅瓦群。固定 $v$ 時，要求 $\zeta_q^{jp}=1$。由 $\gcd(p,q)=1$，穩定子只有恆等與反演，故

$$
[k(e,u,v):k(e,u)]=q.
$$

反過來以 $t^p$ 的投影作底域，同理得到 $[k(e,u,v):k(e,v)]=p$。因此第二節的 $T_q(v)=(-1)^qT_p(u)$ 已是最小多項式關係。更精確地，代入 $(E,X,Y)=(e,u,v)$ 的 $k$ 多項式環取值核正由 $T_q(Y)-(-1)^qT_p(X)$ 生成。證法是先將其最高次係數歸一化，再做對 $Y$ 的多項式除法。任何非零餘式都會給出低於 $q$ 次的關係，或與 $e,u$ 代數獨立矛盾。

此曲線的正規化有參數 $w=(t+t^{-1})/2$，因 $k(e,u,v)$ 正是反演的固定域。在這個參數下，$u=T_q(w)$、$v=-T_p(w)$。對 $q\ge3$，反演子群的所有共軛之交為平凡群，所以最小多項式的分裂域恰是 $k(e,t)$，伽羅瓦群為階數 $2q$ 的二面體群。投影至 $u$ 在無窮遠有一個分歧指數為 $q$ 的點，因 $T_q(w)$ 在 $w=\infty$ 有 $q$ 階極點。

因此早先的 25,001 個階乘位證書除了排除小分母，也給出一個條件次數下界。若 $S$ 有理，$v=\cos e$ 在 $k(e,\cos1)$ 上的代數次數恰是 $q>q_*$，而 $q_*$ 有 49,547 位十進位數字。任何實際低於此下界的代數關係都能排除有理和。

若 $S=s$ 是代數無理數，$1,i,is$ 在 $\mathbb Q$ 上線性獨立。Lindemann–Weierstrass 定理給出 $e,e^i,e^{is}$ 代數獨立，而 $u$、$v=-\cos s$ 分別給出這兩個指數值的二次方程，所以 $e,u,v$ 也代數獨立。這使有理與代數無理兩個反設在同一組座標中有不同的可檢驗後果，目前兩者都未被原題的無條件取值理論排除。

### $\sin(s-X)$ 為何不能直接用代數係數零點定理

若 $S=s\in k$，則 $\exp(ie)=-\exp(is)$。因 $s>0$，$1$ 和 $is$ 在 $\mathbb Q$ 上線性獨立，故 $e$ 與 $\exp(ie)$ 代數獨立。因此在這個反設下，沒有任何非零、相位全在 $i\mathbb Q$ 且多項式係數在 $k$ 的指數多項式能在 $X=e$ 消失。$X\mapsto\sin(s-X)$ 確在 $e$ 消失，但它的指數係數包含 $\exp(\pm is)$，由 Hermite–Lindemann 定理是超越數。它不滿足代數係數的假設。

另若 $s\in\mathbb Q$，則 $e^s$ 代數於 $k(e)$，且 $\exp(e)=\exp(s)/\exp(\pi)$。由 Nesterenko 定理，在這個反設下，$e,\exp(e),\Gamma(1/4)$ 代數獨立。因此相位全在 $\mathbb Q$、多項式係數在 $K$ 的非零指數多項式，也不能在 $e$ 消失。這兩類分別可排除，仍缺少可認證的零點或代數關係與之矛盾。原題的無理性尚未證明。

### 若和有理，迭代指數在模函數域上的次數與分歧

令 $T=\exp(\pi)$、$G=\Gamma(1/4)$、$V=\exp(e)$、$W=TV=\exp(S)$。Nesterenko 的推論 5 證明 $\pi,T,G$ 代數獨立。令 $C_0$ 為 $k(T,G)$ 在 $\mathbb C$ 裡的相對代數閉包，於是 $\pi$ 在 $C_0$ 上仍超越，可用 $C_0(\pi)$ 作一變數函數域。[Nesterenko 原論文，推論 5](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

假設 $S=s=a/b>0$，其中 $a,b$ 為互質正整數。取 $u=\exp(1/b)$。由 $e=s-\pi$ 得

$$
u^b=s-\pi,\qquad W=u^a,\qquad V=u^a/T.
$$

由 Bézout 恆等式，$u$ 屬於 $C_0(\pi,W)$，所以 $C_0(\pi,V)=C_0(\pi,W)=C_0(\pi,u)$。在 $\pi=s$ 的離散估價下，$s-\pi$ 的估價恰為 $1$。因此 $X^b-(s-\pi)$ 滿足 Eisenstein 判準，得到

$$
[C_0(\pi,V):C_0(\pi)]=b,\qquad
\operatorname{minpoly}_{C_0(\pi)}(V)
=X^b-\frac{(s-\pi)^a}{T^b}.
$$

相同的次數與最小多項式也適用於較小的底域 $k(\pi,T,G)$。將 $\pi$ 視為函數域的坐標 $Y$ 時，這個覆蓋由 $Y=s-u^b$ 給出。對 $b>1$，它恰在 $Y=s$ 和 $Y=\infty$ 全分歧。其餘各點無分歧。已知 $5<S<6$，故在有理和假設下必有 $b>1$。

**加入根式後次數依然是 \(b\)。** 可以在底域中加入所有 $\pi$ 的有理次冪，或更一般地，加入任意多個 $\pi-r$ 的根式，其中各個 $r\in C_0$ 皆與 $s$ 相異。令 $z=Y-s$，則 $\pi-r$ 對應到 $s-r+z$，常數項非零。其任意 $n$ 次方根都可在 $C_0[[z]]$ 以二項式展開取得。故每個有限根式合成域在 $Y=s$ 上有分歧指數 $1$ 的位置。在該估價下，$s-Y$ 仍有估價 $1$，所以 $X^b-(s-Y)$ 仍滿足 Eisenstein。無限合成域上的任何代數關係只涉及有限多個根式，次數因此也保持為 $b$。特別是，由於 $s>0$，加入所有 $\pi$ 的根式符合條件。

更一般地，若一個有限延伸在 $Y=s$ 上有一個分歧指數為 $r_v$ 的位置，則在其正規化估價下，$u$ 的估價是 $r_v/b$。擴張的分歧指數必為 $b/\gcd(b,r_v)$ 的倍數，故加入 $V$ 的代數次數至少為 $b/\gcd(b,r_v)$。只有當底域本身在 $Y=s$ 有分歧時，這個下界才可能比 $b$ 低。

**可以測試的條件。** 若能證明 $V$ 在 $C_0(\pi)$ 上超越，則 $S$ 無理。若能找到 $V$ 的代數方程，而且其函數域在區間 $5.859<Y<5.861$ 裡沒有分歧，也能證明 $S$ 無理。另一個充分條件是在加入所有 $\pi$ 的根式後，找到一個對 $V$ 的非零多項式，其次數不超過第 25,001 個階乘位的 Farey 證書給出的下界 $q_*$。該下界有 49,547 位，而有理假設要求代數次數恰為 $b>q_*$。

### 同一複乘域的 Ramanujan 取值生成域

取 $\tau_0=i$ 或 $\tau_0=\zeta=\exp(2\pi i/3)$。令 $\mathcal M_{\tau_0}$ 為 $k$ 上由下列數值生成的域。對每個 $\tau\in\mathbb Q(\tau_0)\cap\mathbb H$，加入 $q_\tau=\exp(2\pi i\tau)$、$E_2(\tau),E_4(\tau),E_6(\tau)$，以及這三個級數對 $q\,d/dq$ 的各階導數在 $q_\tau$ 的取值。則無條件有

$$
\begin{aligned}
\mathcal M_i&=k\bigl(\pi,\Gamma(1/4)^4,(e^\pi)^{1/n}:n\ge1\bigr),\\
\mathcal M_{\zeta}&=k\bigl(\pi,\Gamma(1/3)^6,(e^{\pi\sqrt3})^{1/n}:n\ge1\bigr).
\end{aligned}
$$

**證明。** 對兩種 $\tau_0$，分別取曲線 $y^2=4x^3-4x$ 和 $y^2=4x^3-4$ 的格 $\Lambda=\omega(\mathbb Z+\tau_0\mathbb Z)$，其中 $\omega$ 是正實完整週期。兩種週期平方分別是 $\Gamma(1/4)^4/\pi$ 和 $\Gamma(1/3)^6/\pi^2$ 的非零代數倍，可由完整週期積分的 Beta 函數值算出。乘以 $\tau_0$ 保留 $\Lambda$，故對 ζ 函數的準週期有 $\eta_\Lambda(\tau_0\omega)=\tau_0^{-1}\eta_\Lambda(\omega)$。代入 Legendre 關係，得到 $\eta_\Lambda(\omega)=\pi/(\omega\operatorname{Im}\tau_0)$。[Nesterenko 的週期公式與 Legendre 關係，推論 3 至 5](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

對任意 $\tau\in\mathbb Q(\tau_0)\cap\mathbb H$，令 $\Lambda_\tau=\omega(\mathbb Z+\tau\mathbb Z)$，選正整數 $N$ 使 $N\Lambda\subset\Lambda_\tau$，指數為 $d=N^2\operatorname{Im}\tau_0/\operatorname{Im}\tau$。取 $\Lambda_\tau/(N\Lambda)$ 的一組代表 $R$，其中零類取 $0$，並令 $c_\tau=\sum_{t\in R\setminus\{0\}}\wp_{N\Lambda}(t)$。比較兩邊的極點和 Laurent 常數項得到

$$
\wp_{\Lambda_\tau}(z)=\sum_{t\in R}\wp_{N\Lambda}(z+t)-c_\tau.
$$

$t$ 為代數曲線上的扭點，故 $\wp_{N\Lambda}(t)$ 和 $\wp'_{N\Lambda}(t)$ 為代數數，其後各階導數也由微分方程得到代數值。比較 $z^2,z^4$ 項可知 $g_2(\Lambda_\tau),g_3(\Lambda_\tau)$ 為代數數。另一方面，將上式積分成 ζ 函數的跡公式，再平移 $z\mapsto z+\omega$。平移會置換代表，並產生總和為 $d\omega$ 的週期修正，所以

$$
\eta_{\Lambda_\tau}(\omega)
=\eta_{N\Lambda}(d\omega)+\omega c_\tau
=\frac{d}{N^2}\eta_\Lambda(\omega)+\omega c_\tau
=\frac{\pi}{\omega\operatorname{Im}\tau}+\omega c_\tau .
$$

由 Ramanujan 級數的週期公式，

$$
E_2(\tau)=\frac{3}{\pi\operatorname{Im}\tau}
          +\frac{3c_\tau\omega^2}{\pi^2},\qquad
E_4(\tau)=\frac{3g_2(\Lambda_\tau)\omega^4}{4\pi^4},\qquad
E_6(\tau)=\frac{27g_3(\Lambda_\tau)\omega^6}{8\pi^6}.
$$

兩種情形的 $q_\tau$ 分別是單位根乘上 $e^\pi$ 或 $e^{\pi\sqrt3}$ 的有理次冪，所有導數則由 Ramanujan 的微分方程閉合。這證明了所列兩個生成域的正向包含。[Nesterenko，式 (1) 與推論 3 的公式](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

反過來，$E_2(\tau_0)=3/(\pi\operatorname{Im}\tau_0)$ 給出 $\pi$。取 $\tau=i/(2n)$ 或 $i\sqrt3/(2n)$，取得全部 nome 的 $n$ 次根。最後取 $\tau=\tau_0/2$，此時指數為 $2$ 且 $c_\tau=\wp_\Lambda(\tau_0\omega/2)\ne0$。在六角格情形，三個非零二扭點的 $x$ 坐標都是 $x^3=1$ 的根。在方格情形，若 $\wp_\Lambda(i\omega/2)=0$，由旋轉對稱也有 $\wp_\Lambda(\omega/2)=0$，與兩個相異二扭點的 $x$ 坐標相異矛盾。因此 $E_2(\tau_0/2)$ 的公式給出 $\omega^2$，從而給出對應的 Gamma 冪。反向包含也成立。

### 任意虛二次域的同類生成域

對整數 $D\ge2$，取 $\tau_0=u=i\sqrt D$，將 $\omega>0$ 選為使 $\Lambda=\omega(\mathbb Z+u\mathbb Z)$ 的 $g_2=1$。由 $q_u$ 為正實數及 $E_4(u)>0$ 可做此正規化。由複乘性，$j(u)$ 為代數數，因而 $g_3$ 也為代數數。$g_2,g_3$ 均非零，因 $i$ 和 $\zeta$ 的模群軌道的虛部至多為 $1$，而 $\operatorname{Im}u=\sqrt D>1$。[Nesterenko，§1 對複乘點與橢圓固定點的敘述](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

上一節的跡公式現在還可用於 $u\Lambda\subset\Lambda$，指數為 $D$。設 $C$ 為跡公式中的代數扭點和，$\eta_1=\eta_\Lambda(\omega)$、$\eta_2=\eta_\Lambda(u\omega)$。因 $D\omega=u(-u\omega)$，有

$$
\eta_1=\eta_{u\Lambda}(D\omega)+\omega C
=-u^{-1}\eta_2+\omega C .
$$

代入 $\omega(u\eta_1-\eta_2)=2\pi i$，即 $\eta_1=\pi/(\sqrt D\,\omega)+C\omega/2$。再用 $N\Lambda\subset\Lambda_\tau$ 的同一論證，得到每個 $\tau\in\mathbb Q(u)\cap\mathbb H$ 的 $E_2(\tau)$ 是 $1/\pi$ 和 $(\omega/\pi)^2$ 的代數係數線性組合，其中 $1/\pi$ 的係數是 $3/\operatorname{Im}\tau$。$E_4(\tau)$ 和 $E_6(\tau)$ 分別是 $(\omega/\pi)^4$ 和 $(\omega/\pi)^6$ 的代數倍。

反過來，$E_6(u)/E_4(u)$ 給出 $(\omega/\pi)^2$，然後 $E_2(u)$ 給出 $\pi$。取 $\tau=i\sqrt D/(2n)$ 可取得 $T_D=e^{\pi\sqrt D}$ 的全部 $n$ 次根。故這一族 Ramanujan 取值的生成域恰為

$$
\mathcal M_u=k\bigl(\pi,\omega^2,T_D^{1/n}:n\ge1\bigr).
$$

**對原題的效力。** 若 $S=a/b$ 為既約有理數，則 $W=e^S$ 在上述每個取值域上的次數都恰為 $b$，即使在任一域加入 $\pi$ 的全部根式也一樣。理由是 Nesterenko 的推論 4、5 各自保證 $\pi$ 超越於該族的週期和 nome 所生成的係數域，故 $X^b-(S-\pi)$ 在 $\pi=S$ 的 Eisenstein 論證仍然適用。在方格複乘域 $\mathcal M_i$，因 $T=e^\pi$ 已屬於底域，$e^e=W/T$ 的次數也恰為 $b$。對其餘虛二次域，$e^e$ 對該域代數當且僅當 $e^\pi$ 對該域代數，個別次數還需要額外資訊。生成域及更正後的次數敘述均已由 GPT‑6.2 Sol 核對。[Nesterenko，推論 4 與 5](https://www.mathnet.ru/links/14cb2e3131de83d7fbb9a1cd521d43f3/sm158_eng.pdf)

因此，若能把 $W$ 寫成任一單獨複乘域中的 Ramanujan 取值的有理式，或把 $e^e$ 寫成方格複乘域中這類有理式，就能排除 $S$ 有理，因為已知 $b>1$。目前尚未建立這樣的表示。

### 合併複乘域後的超越次數下界

取互異質數 $p_1,\dots,p_r$，$r\ge2$。令 $\mathcal D$ 為它們的所有子集乘積，含空積 $1$。令 $F=\mathbb Q(\sqrt{p_1},\dots,\sqrt{p_r})$、$N=2^r$。數列 $(\sqrt D)_{D\in\mathcal D}$ 為 $F$ 的有理基底。對任意固定非零實數 $z$，有

$$
\operatorname{trdeg}_k k\bigl(\exp(z\sqrt D):D\in\mathcal D\bigr)\ge N/2 .
$$

使用 Diaz 的定理，兩組因子分別取 $(z\sqrt D)_{D\in\mathcal D}$ 和 $(\sqrt D)_{D\in\mathcal D}$。各組有理線性獨立。一個係數絕對值至多為 $H$ 的非零整數組合 $\sum n_D\sqrt D$ 是代數整數，域範數為非零整數，而其其餘共軛為 $O_F(H)$，故其絕對值 $\gg_F H^{-(N-1)}$。乘上固定非零的 $z$ 不改變所需的線性獨立性測度。每個乘積 $z\sqrt D\sqrt E$ 是某個 $z\sqrt B$ 的整數倍，其中 $B$ 是 $DE$ 的無平方因子部分，仍在 $\mathcal D$。因此所有指數取值都落在同一個生成域，Diaz 的下界為 $\lfloor N^2/(2N)\rfloor=N/2$。[Diaz 原論文](https://www.sciencedirect.com/science/article/pii/0022314X89900498) · [技術條件與定理 2.7 的敘述](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LN1752-14-2001.pdf)

取 $z=\pi$ 即得到同時適用於多個複乘域的結論。舉例來說，$e^{\pi\sqrt2},e^{\pi\sqrt3},e^{\pi\sqrt6}$ 中至少一個超越於 $k(e^\pi)$，因為四個取值一起的超越次數至少為 $2$。再增加質數，所有複乘 nome 的合成域具有無限超越次數。更一般地，若固定的底域在 $k$ 上超越次數為 $d$，則這 $N$ 個 nomes 中至少有 $\max(0,N/2-d)$ 個在該底域上代數獨立。這個下界還未決定 $\pi$ 是否超越於不同複乘域的週期和 nome 所成的合成域，因此上一節的分歧結論仍須逐域套用。

### 若和是代數數，指數乘積的全部代數關係

沿用 $F,\mathcal D,N$，設 $T_D=\exp(\pi\sqrt D)$、$U_D=\exp(e\sqrt D)$，以及 $W_D=T_DU_D=\exp(S\sqrt D)$。若 $S=s\in k$，則 $(s\sqrt D)_{D\in\mathcal D}$ 有理線性獨立，所以 $(W_D)_{D\in\mathcal D}$ 代數獨立。又因 $\pi=s-e$，把 $\pi$ 加入等同於把 $\exp(1)$ 加入。有理數 $1$ 屬於 $sF$ 當且僅當 $s\in F$。由 Lindemann–Weierstrass 定理，

$$
\operatorname{trdeg}_k k(\pi,W_D:D\in\mathcal D)
=N+\mathbf1_{s\notin F}.
$$

更精確地，考慮代入 $X\mapsto\pi$、$Z_D\mapsto W_D$ 的環 $k[X,Z_D^{\pm1}:D\in\mathcal D]$。若 $s\notin F$，取值核為零。若 $s\in F$，取本原整數關係
$$
s\sum_{D\in\mathcal D}m_D\sqrt D=B>0,\qquad
\gcd(B,(m_D)_{D\in\mathcal D})=1.
$$
則取值核恰由

$$
(s-X)^B-\prod_{D\in\mathcal D} Z_D^{m_D}
$$

生成。證明時令 $H=s-X$。在上式所定義的商環中，$H^B$ 是單位，故 $H$ 也是單位。將 $H$ 寫成 Laurent 變數後，本原指數向量可延伸為整係數可逆的基底。換元便把那條方程化成一個 Laurent 變數等於 $1$。因此商環同構於 $N$ 變數的 Laurent 多項式環，而 $(W_D)$ 已有超越次數 $N$，所以取值時不會再有新的多項式關係。

若 $s=a/b$ 為既約有理數，上式簡化為 $(s-X)^a-Z_1^b$。特別是，所有 $D>1$ 的 $W_D$ 都在 $k(\pi)$ 上代數獨立。這提供了不必使用分母數值下界的判準。若找到任一個非平方 $D$，使 $e^{e\sqrt D}e^{\pi\sqrt D}$ 在 $k(\pi)$ 上代數，便能排除有理和。更一般地，在 $s$ 為代數數的前提下，對每個非零代數 $\alpha$ 有

$$
\exp(\alpha s)\text{ 在 }k(\pi)\text{ 上代數}
\quad\Longleftrightarrow\quad \alpha s\in\mathbb Q .
$$

正向是因為 $\alpha s$ 若為代數無理數，$1,\alpha s$ 有理線性獨立，從而 $e$ 和 $\exp(\alpha s)$ 代數獨立。反向使用 $\exp(\alpha s)$ 是 $e$ 的有理次冪。故若對兩個不同的無平方因子正整數 $D$，同時證出上述兩個 $W_D$ 都在 $k(\pi)$ 上代數，就能直接證出 $S$ 超越。以上下界和取值核已由 GPT‑6.2 Sol 核對。目前仍未建立所需的 $W_D$ 代數關係。[Lindemann–Weierstrass 的線性形式](https://arxiv.org/abs/2306.14352)

### 指數乘積給出一個超越性判準

在較小的底域 $k(\pi)$，若 $S=s$ 有理，$W$ 的最小多項式是 $X^b-(s-\pi)^a$，所以其次數仍恰為 $b$。這裡取的是乘積 $W=TV$。因 $T$ 超越於 $k(\pi)$ 而 $W$ 對該域代數，在有理和假設下，單獨的 $V$ 超越於 $k(\pi)$。

若 $S=s$ 為代數無理數，$1,s$ 有理線性獨立。Lindemann–Weierstrass 定理給出 $e$ 與 $\exp(s)=W$ 代數獨立。由 $\pi=s-e$，$W$ 超越於 $k(\pi)$。因此，**若能證明 \(W=e^\pi e^e\) 在 \(k(\pi)\) 上代數，且代數次數不超過 \(q_*\)，就能證出 \(S\) 超越**。在這兩個反設下的次數與分歧推導均已由 GPT‑6.2 Sol 核對。目前尚未找到對 $V$ 或 $W$ 的此類代數方程。[Lindemann–Weierstrass 的線性形式](https://arxiv.org/abs/2306.14352)

### 有限超越次數的係數域與指數乘積

對 $\alpha\in k$，令 $W_\alpha=\exp(\alpha S)$。若 $B\subset k$ 是有限維有理向量空間，寫 $W(B)=\{W_\alpha:\alpha\in B\}$。只需檢查一組有理基底，即可判定 $W(B)$ 是否全在某固定域上代數，因其餘元素皆為基底取值的有理次冪之積。

**完整超越次數等式〔紙筆證明〕。** 假設 $S=s\in k$。由 $\pi=s-e$ 及 Lindemann–Weierstrass 定理，

$$
\operatorname{trdeg}_k k(\pi,W(B))
=\dim_{\mathbb Q}(sB+\mathbb Q)
=\dim_{\mathbb Q}B+\mathbf1_{1/s\notin B}.
$$

**倒數張成判準〔Lean 已驗證〕。** 若一個含 $\pi$ 的域 $K$ 在 $k$ 上超越次數為 $r$，且 $W(B)$ 在 $K$ 上代數、$\dim_{\mathbb Q}B=r$，則 $1/s\in B$。Lean 版本以 $B$ 的一組基底表述，允許 $\operatorname{trdeg}_k K\le\dim_{\mathbb Q}B$，見 [`inv_sum_mem_span_of_trdeg_le`](../ePiLean/EPi/ExpSumCriteria.lean#L181)。例如取上一節任一個超越次數為三的複乘取值域，以及 $B=\operatorname{span}_{\mathbb Q}\{\sqrt2,\sqrt3,\sqrt5\}$。若三個相應的指數乘積全在該域上代數，便可排除 $S$ 有理，因為 $B$ 沒有非零有理元素。

**兩個取值域同時達到次數上限時〔紙筆證明〕。** 記 $A_s(B)=k(W(B))^{\mathrm{alg}}$，上標表示在 $\mathbb C$ 中的相對代數閉包。若 $s\in k$，有

$$
A_s(B_1)\cap A_s(B_2)=A_s(B_1\cap B_2).
$$

取交集的一組基底，再各自延伸成 $B_1$ 和 $B_2$ 的基底。其聯集是 $B_1+B_2$ 的基底。乘以非零代數數 $s$ 再取指數，Lindemann–Weierstrass 定理保證所得各值代數獨立。以 $A_s(B_1\cap B_2)$ 為底，兩組新增值的個數若分別為 $m,n$，則合在一起有超越次數 $m+n$。若兩個相對代數閉包有一個共同元素超越於底域，先加入該元素後，各組的超越次數至多為 $m-1,n-1$，與合併後的次數矛盾。

在上一段的次數達標條件下，$K_j^{\mathrm{alg}}=A_s(B_j)$，因包含關係兩邊的超越次數相同。若兩個 $K_j$ 都含 $\pi$，則 $1/s$ 必在 $B_1\cap B_2$。所以，若兩個複乘取值域各自允許三個乘積，且對應三維有理向量空間的交集為零，就能證出 $S$ 超越。這裡要求的是兩個張成空間的交集。

**加入其他代數指數的指數值〔紙筆證明〕。** 取數域 $E$，令 $\mathcal A_E=k(\exp\beta:\beta\in E)^{\mathrm{alg}}$。在 $S=s\in k$ 的前提下，$\pi=s-e$ 屬於 $\mathcal A_E$，而

$$
\operatorname{trdeg}_{\mathcal A_E}\mathcal A_E(W(B))
=\dim_{\mathbb Q}B-\dim_{\mathbb Q}(B\cap s^{-1}E).
$$

這是 Lindemann–Weierstrass 對 $E+sB$ 的基底給出的差值。若 $B\subset F$，其中 $F$ 也是數域，取非零 $\beta\in F\cap s^{-1}E$ 時有

$$
F\cap s^{-1}E=\beta(E\cap F).
$$

因為任一非零元素 $\alpha$ 與 $\beta$ 的比 $\alpha/\beta$ 同時在 $F$ 和 $E$，反過來，$\beta$ 乘上 $E\cap F$ 的任一元素也符合條件。因此，若 $E\cap F=\mathbb Q$，對於一個在 $\mathcal A_E$ 之上至多再引入 $d$ 個超越次數的係數域，至多只能容納 $d+1$ 個有理線性獨立相位的乘積。若 $s$ 有理且取 $B\cap E=\{0\}$，上限則為 $d$。

**雙二次域例子〔紙筆推導〕。** 取 $E=\mathbb Q(\sqrt5,\sqrt7)$、$F=\mathbb Q(\sqrt2,\sqrt3)$。兩域的交集為 $\mathbb Q$。若 $W_{\sqrt2},W_{\sqrt3}$ 都在

$$
k(\pi,e^{\sqrt5},e^{\sqrt7},e^{\sqrt{35}})
$$

上代數，就能證出 $S$ 超越。若只證出其中的 $W_{\sqrt2}$ 在此域上代數，也已足以排除有理 $S$。若再把 $e^\pi,\Gamma(1/4)$ 加入係數域，額外超越次數至多為二。因此，在這個更大的域上證出 $W_{\sqrt2},W_{\sqrt3},W_{\sqrt6}$ 都代數，仍足以排除有理 $S$。再加入對 $W_1$ 的代數性，就能排除全部代數 $S$。

以上有限次數、交集與相對次數的推導均已由 GPT‑6.2 Sol 核對。當前的缺口是把實際的指數乘積放進上述任一個係數域的代數閉包。[Lindemann–Weierstrass 的線性形式](https://arxiv.org/abs/2306.14352)

#### Lean 形式化紀錄

原始碼在 [`ExpSumCriteria.lean`](../ePiLean/EPi/ExpSumCriteria.lean)。下表中的一般單相位與雙相位判準，取有理線性獨立的代數數 $v_i$，其中一個等於 $1$。令 $E\subset\mathbb C$ 為包含所有 $v_i$ 的數域或含 $\mathbb Q$ 的中間域，並令 $K=k(\pi,e^{v_i}:i)$。下表的相位 $a,b,a_i$ 都是代數數。

| 結論 | 狀態 | Lean 定理 |
|---|---|---|
| 指數張成引理。若 $x$ 是代數數，且 $e^x$ 在 $k(e^{v_i}:i)$ 上代數，則 $x$ 在有理線性獨立的代數數 $v_i$ 的有理張成空間中。 | **Lean 已驗證** | [`exponent_mem_span`](../ePiLean/EPi/ExpSumCriteria.lean#L35) |
| 單相位無理性判準。若 $a\notin E$ 且 $W_a$ 在 $K$ 上代數，則 $S$ 無理。 | **Lean 已驗證** | [`sum_ne_rat_of_one_phase`](../ePiLean/EPi/ExpSumCriteria.lean#L98) |
| 雙相位超越性判準。若 $b\ne0$、$a/b\notin E$，且 $W_a,W_b$ 都在 $K$ 上代數，則 $S$ 超越。 | **Lean 已驗證** | [`sum_transcendental_of_two_phases`](../ePiLean/EPi/ExpSumCriteria.lean#L115) |
| 超越次數下界。若 $S$ 代數，$K$ 是含 $k$ 和 $\pi$ 的任意域，各 $W_{a_i}$ 都在 $K$ 上代數，且 $1,a_1S,\ldots,a_nS$ 有理線性獨立，則 $\operatorname{trdeg}_k K\ge n+1$。 | **Lean 已驗證** | [`rank_lower_bound`](../ePiLean/EPi/ExpSumCriteria.lean#L135) |
| 倒數張成判準。若 $S$ 代數，$K$ 是含 $k$ 和 $\pi$ 的任意域，各 $W_{a_i}$ 都在 $K$ 上代數，$a_i$ 有理線性獨立，且 $\operatorname{trdeg}_k K\le n$，則 $1/S$ 在 $a_i$ 的有理張成空間中。 | **Lean 已驗證** | [`inv_sum_mem_span_of_trdeg_le`](../ePiLean/EPi/ExpSumCriteria.lean#L181) |
| $\sqrt2$ 無理性判準。若 $W_{\sqrt2}$ 在 $k(\pi,e)$ 上代數，則 $S$ 無理。 | **Lean 已驗證** | [`sum_ne_rat_of_sqrt_two`](../ePiLean/EPi/ExpSumCriteria.lean#L269) |
| $\sqrt2,\sqrt3$ 超越性判準。若 $W_{\sqrt2},W_{\sqrt3}$ 都在 $k(\pi,e)$ 上代數，則 $S$ 超越。 | **Lean 已驗證** | [`sum_transcendental_of_sqrt_two_three`](../ePiLean/EPi/ExpSumCriteria.lean#L278) |

要用表中的判準解決原題，仍需證明相應的實際指數取值在指定域上代數。

整份檔案已用 Lean 和 Mathlib `v4.36.0` 驗證。檔尾的 `#print axioms` 顯示七個結論只依賴 `propext`、`Classical.choice` 和 `Quot.sound`。`Diaz.LindemannWeierstrass` 提供形式化的 Lindemann–Weierstrass 定理。以下命令假設已安裝 Elan，且從 `ExpSumCriteria.lean` 所在資料夾執行。[Lean 形式化原始碼](https://github.com/carlok/diaz-modulus-lean/blob/465147a3ec8bec43ad0046c1f3ccdfc41afc88cf/Diaz/LindemannWeierstrass.lean)

```sh
git clone https://github.com/carlok/diaz-modulus-lean.git
cd diaz-modulus-lean
git checkout --detach 465147a3ec8bec43ad0046c1f3ccdfc41afc88cf
lake exe cache get
lake build Diaz.LindemannWeierstrass
lake env lean ../ExpSumCriteria.lean
```

## 十五、整係數混合積分核的最佳一致範數

Runlong Yu 的混合核可用整係數多項式 $Q$ 改寫。取 $A=Q(1)$、$B=Q(0)$，並令 $w(x)=4/(1+x^2)$，則

$$
K_Q(x)=e^x(Q'(x)+Q(x))+Aw(x),\qquad
\int_0^1 K_Q(x)\,dx=A(e+\pi)-B=:L.
$$

這是該文混合核的端點參數化。事實上 $P=Q'+Q$ 與 $Q=\sum_{j\ge0}(-1)^jP^{(j)}$ 都把整係數多項式送到整係數多項式。本節的下確界都在 $[0,1]$ 上，並固定整數 $A,B$。其中 $\|u\|_{\mathbb R/\mathbb Z}$ 表示到最近整數的距離。[Runlong Yu，命題 4.2](https://arxiv.org/pdf/2606.17303)

### 固定整數端點與導數仍可一致逼近

若 $f\in C^r([0,1])$，且對 $0\le j\le r$，兩端的 $f^{(j)}/j!$ 都是整數，則可以用保留這些端點導數的整係數多項式在 $C^r$ 範數下逼近 $f$。

先用 $\mathbb Z[X]$ 中的中國剩餘定理，選一個整係數多項式匹配兩端 Taylor 展開的前 $r+1$ 項。所用的 $(X^{r+1})$ 與 $((X-1)^{r+1})$ 互質，因它們分別是兩個互質理想的冪。減去此多項式後，餘函數 $g$ 在端點到 $r$ 階的導數全為零。

對 $g$ 取 $N$ 次 Bernstein 多項式。在基底 $x^k(1-x)^{N-k}$ 中，把首尾各 $r+1$ 個係數置零，其餘係數四捨五入為整數。除回 $\binom Nk$ 後，首尾的係數誤差是 $g(k/N)=o(N^{-r})$ 或其右端對應值，其餘的誤差至多為 $1/(2\binom N{r+1})=O(N^{-r-1})$。Bernstein 基底的 $j$ 階導數估計將最大係數誤差至多放大 $2^jN^j$，對 $j\le r$ 仍趨零。原 Bernstein 多項式在 $C^r$ 內收斂，這可由其導數的有限差分公式得到。最後加回一開始的整係數多項式，即保留全部指定端點導數。

### 原核的精確範數與兩個同餘條件

對原來的 $w(x)=4/(1+x^2)$，有

$$
\inf_Q \|K_Q\|_\infty
=\max\left\{|L|,\ e\left\|\frac{2A}{e}\right\|_{\mathbb R/\mathbb Z}\right\}.
$$

下界來自積分和 $K_Q(1)=eJ+2A$，其中 $J=Q'(1)+A\in\mathbb Z$。為達到下確界，取最近的 $r_1=eJ+2A$。構造一個連續目標核 $K$，使 $K(0)=0$、$K(1)=r_1$、$\int_0^1K=L$。例如在兩端寬度 $\delta$ 的區間內線性接到中央常數 $c=(L-\delta r_1/2)/(1-\delta)$。送 $\delta\to0$ 即得所需的範數上界。

解 $Q'+Q=e^{-x}(K-Aw)$，初值 $Q(0)=B$。積分恆等式保證 $Q(1)=A$。由目標核的兩個端點值又得 $Q'(0)=-B-4A$、$Q'(1)=J-A$，皆為整數。用上述 $C^1$ 逼近即可將目標核以整係數 $Q$ 任意逼近。

若要求 $K_Q\ge0$ 且 $L>0$，下確界相應為 $\max\{L,e\{2A/e\}\}$，其中 $\{\cdot\}$ 表示分數部分。證明在 $x=1$ 改選最小非負的 $r_1$，並在兩端用短的光滑接合取代線段。具體地，取 $K'(0)>0$ 且與 $B$ 同奇偶，即使解出的 $Q''(0)$ 為偶整數。在 $1$ 也可選一個偶整數 $Q''(1)$ 來指定 $K'(1)$。若 $r_1=0$，便選 $K'(1)<0$。端點線性函數和正的中央平台以取值在 $[0,1]$ 的光滑截斷接合，再用平台高度調準積分。令兩端區間夠窄，範數就可逼近所列下界。解出的 $Q$ 在 $C^2$ 內用整係數多項式逼近，會讓核連同一階導數一致逼近。保留端點與其導數，便保住端點內側和整個開區間的正性。

不要求正性時，二維抽屜原理無條件給出 $A\to\infty$，使 $AS$ 和 $2A/e$ 同時趨近整數，所以原核的範數無條件可以趨零。若 $S$ 有理，這些足夠小的核之積分必為零。單靠一致小值不足以控制非零性。

若同時要求積分嚴格正，則原核的條件是 $\{AS\}$ 和 $\{2A/e\}$ 從正側同時趨零。特別地，若存在正整數 $r,t$ 使 $rS+t(2/e)\in\mathbb Q$，這種趨近便不可能。因為 $r\{AS\}+t\{2A/e\}$ 屬於固定分母的有理格，無法從正側趨零。反過來，若 $S$ 無理且沒有這類同號關係，Kronecker 定理給出正側同時趨近。若沒有任何有理關係，軌道在二維環面稠密。若只有異號的關係，限制 $A$ 到清除常數有理分母的倍數上，軌道在通過原點的一維子環面上稠密，而其方向含有兩座標均正的短線段。這也說明原核的正性可能額外受到第二個同餘限制。

### 改動零積分項後，正核條件恰等價於原題

改取

$$
w_0(x)=\frac{4}{1+x^2}+2-4x .
$$

它的積分仍是 $\pi$，但 $w_0(0)=6$、$w_0(1)=0$。相同的插值與 $C^1$ 證明給出 $\inf_Q\|e^x(Q'+Q)+Aw_0\|_\infty=|L|$。因為兩端的目標核都可取零，所需導數分別是 $Q'(0)=-B-6A$ 和 $Q'(1)=-A$，沒有第二個同餘條件。

當 $L>0$，甚至要求核在 $(0,1)$ 嚴格正，下確界仍恰為 $L$。沿用上節的正平台構造，令兩端核值為零。$w_0'(0)=-4$、$w_0'(1)=-6$，所以 $K'(0)=Q''(0)-B-16A$ 可取與 $B$ 同奇偶的正整數，$K'(1)=e(Q''(1)-A)-6A$ 可藉選偶整數 $Q''(1)$ 使其為負。以固定端點導數的 $C^2$ 逼近保留正性，並把範數逼近 $L$。

於是對這個修改後的核，存在正整數 $A_n$ 與正核 $K_{Q_n}$ 使 $\|K_{Q_n}\|_\infty\to0$，**當且僅當 $e+\pi$ 無理**。反向是因為正積分 $A_nS-B_n$ 若有固定有理分母便不可能趨零。正向若 $S$ 無理，可取 $A_n$ 使 $0<\{A_nS\}\to0$，令 $B_n=\lfloor A_nS\rfloor$，再套用精確範數結果。這個構造已經把逼近階段解決。要完成原題，仍須在不預設無理性的情況下，同時保證線性形式趨零並保持嚴格正。

### 次數固定時的解析下界

兩種核都還有一個與整係數性無關的次數障礙。取 $f(x)=e^{-x}w(x)$，用 $w_0$ 時亦同。置 $x=(z+z^{-1}+2)/4$，再令 $z_0$ 為 $z+z^{-1}=2(-1+2i)$ 在單位圓外的根，$\rho=|z_0|>1$。函數 $f(x(z))$ 在 $|z|>1$ 只有 $z_0,\overline{z_0}$ 兩個單極點。沿單位圓的正次 Laurent 係數 $c_k$ 可由移線至任意固定半徑 $R>\rho$ 得到

$$
c_k=2\Re(Cz_0^{-k})+O_R(R^{-k}),\qquad C\ne0.
$$

因 $z_0$ 非實，相鄰的兩個餘弦因子不可能同時趨零。因此 $\max(|c_{d+1}|,|c_{d+2}|)\gg\rho^{-d}$。次數至多 $d$ 的多項式，其對應的兩個 Laurent 係數都為零，故 $f$ 的最佳實多項式一致逼近誤差 $E_d(f)$ 至少為這個量。截斷切比雪夫級數也給出上界 $E_d(f)\ll\rho^{-d}$。於是對 $A\ne0$、$\deg Q=d$，由 $e^x\ge1$ 得

$$
\|K_Q\|_\infty\ge |A|E_d(f)\gg |A|\rho^{-d}.
$$

這和前面的精確下確界相容，因為那裡容許次數任意增加。若要用固定形式控制複雜度，這裡給出了 $d\ge\log(|A|/\|K_Q\|_\infty)/\log\rho-O(1)$ 的必要條件。[切比雪夫係數的 Laurent 積分表示](https://people.maths.ox.ac.uk/trefethen/trefethen_sample.pdf)

### 整係數條件排除按次數指數衰減

仍取 $w$ 為上節的 $w(x)=4/(1+x^2)$ 或 $w_0(x)=4/(1+x^2)+2-4x$。令 $d=\deg Q$、$A=Q(1)\ne0$、$B=Q(0)$、$\eta=\|K_Q\|_\infty$。以上節的 $\rho$ 為準，整係數條件給出更強的一致下界

$$
-\log\eta
\le \bigl(2\log\rho+o(1)\bigr)\frac{d\log\log d}{\log d},
\qquad d\longrightarrow\infty.
$$

因此這類核無法隨其次數按任何固定正指數速率趨零。關鍵是每多消失一階端點導數，就使下一階非零導數的算術下界增大。

**端點消失與階乘整除。** 寫 $G=e^{-x}K_Q=P+A e^{-x}w$，其中 $P=Q'+Q$ 是整係數多項式。令 $w_k=[x^k]w(x)\in\mathbb Z$，$c=w(0)\ne0$。若 $G^{(j)}(0)=0$ 對 $0\le j\le r$ 都成立，則對每個 $j\le r$ 有

$$
j!\mid A b_j,\qquad
b_j=j![x^j]e^{-x}w(x)
=(-1)^j\sum_{k=0}^j(-1)^k j(j-1)\cdots(j-k+1)\,w_k.
$$

對 $p\nmid c$，取不超過 $r$ 的最大 $p$ 倍數 $j$。若 $j>0$，則 $b_j\equiv(-1)^j c\pmod p$，且 $v_p(j!)=v_p(r!)$，故 $v_p(A)\ge v_p(r!)$。對 $p\mid c$，令 $\ell=v_p(c)+1$，改取最大的 $p^\ell$ 倍數 $j\le r$。若 $j>0$，有 $v_p(b_j)=v_p(c)$，而 $v_p(r!)-v_p(j!)$ 至多是 $v_p((p^\ell-1)!)$，因為 $j$ 與 $r$ 的間距小於 $p^\ell$。若 $j=0$，同一常數已界住 $v_p(r!)$。合併得到

$$
r!\mid C_w A,\qquad
C_w=\prod_{p\mid c}p^{v_p(c)+v_p((p^{v_p(c)+1}-1)!)} .
$$

對第一個核，可先提出 $4$，對 $1/(1+x^2)$ 套用 $c=1$，直接得 $r!\mid4A$。此外由 $Q=e^{-x}(B-A\int_0^x w(t)\,dt)+O(x^{r+2})$，取第 $r$ 階係數並乘 $r!$，可得 $r!\mid C_w B$。這裡積分項乘 $r!$ 後是整數，因每項係數包含 $r!/(k(r-k)!)$，其中 $1\le k\le r$。

**由範數反推更多消失。** 將 $f=e^{-x}w(x)$ 的切比雪夫級數截到 $d$ 次，記為 $S_d$。其係數為 $O(\rho^{-k})$，而上一節給出 $|A|\rho^{-d}\ll\eta$，所以 $\|P+AS_d\|_\infty\ll\eta$。對 $[0,1]$ 上次數至多 $d$ 的實多項式，Markov 高階不等式的第 $j$ 階因子至多為 $(2d^2)^j/(2j-1)!!$。同一不等式用於切比雪夫尾項時，可用

$$
\sum_{k>d}\rho^{-k}k^{2j}\ll \rho^{-d}d^{2j}
\qquad (0\le j\le c_\rho d),
$$

其中取 $2c_\rho<\log\rho$，再用 $(k/d)^{2j}\le\exp(2j(k-d)/d)$。因此在上述範圍內一致有

$$
\|G^{(j)}\|_\infty\ll\eta\,
\frac{(2d^2)^j}{(2j-1)!!}.
$$

若前面到 $j-1$ 階已消失，則 $(j-1)!\mid C_w A$。由 $G^{(j)}(0)=j![x^j]P+A b_j$，可知 $C_w G^{(j)}(0)$ 是 $(j-1)!$ 的倍數。因此只要

$$
C\,\eta\,\frac{j(4d^2)^j}{(2j)!}<1,
$$

其中 $C$ 是固定常數，第 $j$ 階也必消失。第零階由 $G(0)\in\mathbb Z$ 和 $\|G\|_\infty\le\eta$ 啟動。[高階 Markov 不等式](https://publicatio.bibl.u-szeged.hu/22893/1/SATarXivupdate.pdf)

固定 $C_0>\log\rho$，令 $J=\lfloor C_0 d/\log d\rfloor$。對充分大的 $d$，$j(4d^2)^j/(2j)!$ 在 $1\le j\le J$ 遞增，而其最大值的對數由 Stirling 公式得

$$
\log\frac{J(4d^2)^J}{(2J)!}
=\bigl(2C_0+o(1)\bigr)\frac{d\log\log d}{\log d}.
$$

如果 $\eta$ 小到讓以上歸納進行到 $J$，就有 $J!\mid C_w A$，迫使 $\log|A|\ge(C_0+o(1))d$。但解析下界給 $\log|A|\le d\log\rho+\log\eta+O(1)$，當 $\eta<1$ 即矛盾。令 $C_0$ 從上方趨近 $\log\rho$，便得本節首式。

若 $K_Q\ge0$，一階導數估計還給出 $\|K_Q'\|_\infty\ll\eta d^2$。在取得最大值的點附近，於 $[0,1]$ 中可找到長度 $\gg d^{-2}$、核值至少 $\eta/2$ 的區間。因此 $L=\int_0^1 K_Q\gg\eta d^{-2}$，對正核的積分也得到相同的次指數衰減限制。若又要求原核的端點 $(A,B)$ 互質，則 $\eta\gg d^{-6}$。否則上述歸納會使 $0$ 至 $3$ 階全部消失，進而由 $3!\mid4A,4B$ 得 $3\mid A,B$。所以此時有更強的 $L\gg d^{-8}$。

若容許核變號，積分仍可能因正負部分抵消而比範數小。若要求正核，則一列按次數指數衰減的原始整係數積分已被排除，次指數衰減仍然可能。$e+\pi$ 的無理性尚未由此證明。

## 相關文獻

Runlong Yu 的預印本也給出階乘進位、天花板函數遞推與 $e+\pi$ 有理性之間的等價條件，並記錄了同時逼近與混合積分的有限規模檢驗。本筆記第六節的階乘位判準與該文的階乘展開結果相符。該文仍把原題列為公開問題。[Yu 的預印本](https://arxiv.org/abs/2606.17303)

## 核對範圍

GPT‑6.2 Sol 核對了第十五節保留端點導數的整係數 Bernstein 逼近、混合核範數的精確公式、正性版本、切比雪夫次數下界，以及以階乘整除和高階 Markov 不等式排除指數衰減的證明。

GPT‑6.2 Sol 也核對了第十四節的切比雪夫曲線取值理想、次數和分裂域，以及固定相位分母時 $\pi$ 的消失理想。

GPT‑6.2 Sol 獨立核對了第十三節的卷積表示、係數整性、常數項下界、Hermite–Padé 高度主項、除盡係數公因數後的正指數差距、零點偏移漸近式、有理和反設下的零點次數下界、多零點配對的結式與本原高度限制，以及縮放同一多項式消除高度例外的證明。

GPT‑6.2 Sol 也核對了第十二節共同反正切級數的構造、Mahler 定理的適用條件、共同收斂的二項級數反例、馴分歧的估值門檻、指數與對數比較映射的存在性和對數核，以及 Kummer 擴張的分歧度與有理指數和的最佳局部精度。

討論中使用 GPT‑6.2 Sol 獨立核對了 Baker 推論、切比雪夫等式的分支、連分數奇偶性判準與大部分商準週期、對數尺度的逼近極限及其計數、級數分塊與端點、特殊分母遞推、階乘極限、階乘位生成函數的分類、階乘餘量的單調性和跳幅門檻、25,000 個階乘位的 Farey 證書與下一位排除、四項下界、第 017 篇的參數門檻、$\mathbf E$ 及其分式域的代數交集、有限高斯積分值的獨立性、正規化值的關係結構、高斯尾積分的函數域超越性與條件二次方程、高斯混合項的函數分解限制、混合乘積環上的相位同態與整除障礙，以及第十一節參數族的繞行、微分伽羅瓦群、普通點反例、對數類取值限制、歐拉級數的兩側求和、超幾何函數的 Wronskian 和有理核的漸近分離。這些是對所列推導的數學複核。本筆記尚未給出 $e+\pi$ 無理或超越的無條件證明。

[定理與引理總表](e與π研究的定理與引理總表.md) 集合本筆記、兩份專題筆記與 Lean 證明中的結果，逐條列出假設、結論與證明位置。
