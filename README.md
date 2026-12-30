# minlog-test-group

Constructive algebra and analysis formalizations in the **[Minlog](https://www.math.lmu.de/~logik/minlog/)** interactive proof system (LMU Munich), running on **Chez Scheme**.

All **60+ theorems** across this repository are machine-checked by Minlog's proof kernel (`check-proof` / `cdp`) with **zero global assumptions** (`No global assumptions used`, `No free assumption variables`) and support automatic **program extraction** (`proof-to-extracted-term`) via modified realizability.

---

## Repository Structure

| File | Description |
| :--- | :--- |
| `lib/group.scm` | Polymorphic **Bishop-setoid Group Theory** library (`Group`, `GrpPow`, `AbelianGroup`, `Subgroup`, `GroupHom`) — **46 verified theorems** derived purely from minimal left axioms ($e \cdot x \equiv x$ and $x^{-1} \cdot x \equiv e$). |
| `group_examples.scm` | Concrete group models, cross-type homomorphism, kernel subgroup, theorem specialization via `proof-substitute`, and extracted solver program — **14 verified theorems**. |
| `bishop_x2_cont.scm` | Formal proof that $f(x) = x^2$ is **continuous in the sense of Errett Bishop** (uniformly continuous on every compact interval $[a_0, b_0] \subset \mathbb{R}$ with an explicit modulus), formalized both via Minlog's `Cont` algebra and directly on constructive reals `Real` with program extraction of the modulus $\omega_{a_0, b_0}(p)$. |

---

## Highlights

### 1. Polymorphic Constructive Group Theory (`lib/group.scm`)
A group over an arbitrary representation type `alpha` is parameterized by a carrier predicate `G^` and a Bishop setoid equivalence relation `EqG^` over `(gop^, ge^, ginv^)`:
```scheme
(Group (cterm (gx^) G^ gx^) (cterm (gx^,gy^) EqG^ gx^ gy^)) gop^ ge^ ginv^
```

From **minimal left axioms alone**, `lib/group.scm` formally derives:
- **Core algebraic laws**: idempotence cancellation ($x \cdot x \equiv x \implies x \equiv e$, `GroupIdempToUnit`), right inverse (`GroupInvRight`), right unit (`GroupUnitRight`), left/right cancellation (`GroupCancelLeft`, `GroupCancelRight`), uniqueness of unit and inverse (`GroupUnitUnique`, `GroupInvUniqueLeft`, `GroupInvUniqueRight`), double inverse $(x^{-1})^{-1} \equiv x$ (`GroupInvInv`), $e^{-1} \equiv e$ (`GroupInvUnit`), shoe-sock anti-homomorphism $(x \cdot y)^{-1} \equiv y^{-1} \cdot x^{-1}$ (`GroupInvOp`), and constructive unique solvability of $a \cdot z \equiv b$ and $z \cdot a \equiv b$ (`GroupSolveLeft`, `GroupSolveRight`).
- **Natural-number powers (`GrpPow`)**: closure, $e^n \equiv e$, and $x^{m+n} \equiv x^m \cdot x^n$ (`GroupPowPlus`).
- **Abelian groups (`AbelianGroup`)**: commutativity and $(x \cdot y)^{-1} \equiv x^{-1} \cdot y^{-1}$ (`AbelianGroupInvOp`).
- **Subgroups (`Subgroup`)**: every subgroup is itself a `Group` (`SubgroupIsGroup`), plus the classic one-step subgroup criterion $x \cdot y^{-1} \in H$ (`SubgroupCrit`).
- **Cross-type group homomorphisms (`GroupHom` : `alpha => beta`)**: preservation of identity $\varphi(e_1) \equiv_2 e_2$ (`GroupHomUnit`), preservation of inverses $\varphi(x^{-1}) \equiv_2 \varphi(x)^{-1}$ (`GroupHomInv`), and the kernel subgroup theorem $\ker(\varphi) \le G_1$ (`GroupHomKerSubgroup`), together with the polymorphic specialization helper `group-subst-thm`.

### 2. Concrete Models & Program Extraction (`group_examples.scm`)
- **Additive Abelian group of integers** $(\mathbb{Z}, +, 0, -)$ (`IntAddIsGroup`, `IntAddIsAbelianGroup`).
- **Multiplicative Abelian group of non-zero rationals** $(\mathbb{Q}^\times, \cdot, 1, (\cdot)^{-1})$ with proper sub-carrier $|a| > 0$ and fractional setoid equivalence `==` (`RatMulIsGroup`, `RatMulIsAbelianGroup`).
- **Cross-type homomorphism** $\varphi : (\mathbb{Z}, +) \to (\mathbb{Q}^\times, \cdot)$, $k \mapsto 2^k$ (`TwoExpIsGroupHom`), automatically yielding $2^{-k} == (2^k)^{-1}$ (`TwoExpNegViaGroupHom`) and $\ker(\varphi) \le \mathbb{Z}$ (`TwoExpKerIsSubgroup`).
- **Constructive equation solver on $(\mathbb{Q}^\times, \cdot)$** (`RatMulSolveLeft` + soundness proof `RatMulSolveLeftSound`), extracting `[a, b] RatUDiv a * b`.

### 3. Bishop Continuity of $f(x) = x^2$ (`bishop_x2_cont.scm`)
- Formalizes $x \mapsto x^2$ on every compact subinterval $[a_0, b_0]$ both in Minlog's `Cont` representation (`ContSq`) and as an explicit $\forall\exists$-theorem on constructive Cauchy reals (`BishopContSqReal`), extracting the modulus realizer:
  ```scheme
  [a,b,p] p + NatToPos(Succ(cRatLeAbsBound(abs a max abs b)))
  ```
  with machine-checked realizability soundness (`BishopContSqRealSound`).

---

## Prerequisites & Running

1. Install **Chez Scheme** (e.g. `winget install --id Cisco.ChezScheme -e` on Windows) and clone **Minlog** (`dev` branch):
   ```bash
   git clone https://www.math.lmu.de/~minlogit/git/minlog.git
   cd minlog && git checkout dev
   ```
   *(On Windows, run `petite winsetup.ss` inside `minlog/` to generate `init.scm` and `src/minitab.scm`.)*

2. Copy `lib/group.scm` into `minlog/lib/group.scm` (optional — `group_examples.scm` also loads `./lib/group.scm` directly if run from the repository root).

3. Run the proof suites with Chez Scheme:
   ```bash
   scheme /path/to/minlog/init.scm group_examples.scm
   scheme /path/to/minlog/init.scm bishop_x2_cont.scm
   ```
