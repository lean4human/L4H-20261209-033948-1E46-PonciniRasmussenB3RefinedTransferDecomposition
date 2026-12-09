import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators Polynomial

/-- The top (false) and bottom (true) edge of a rectangular diagram. -/
abbrev PonciniBoundary (n : ℕ) := Bool × Fin n

/-- Index the diagram coordinates by boundary connectivity relations. -/
abbrev PonciniDiagram (n : ℕ) := Set (PonciniBoundary n × PonciniBoundary n)

def ponciniComponents {V : Type} (edges : V → V → Prop) : Setoid V where
  r := Relation.EqvGen edges
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- The coefficient of one diagram in a resolved tangle. Each connected component
    disjoint from the boundary contributes one loop fugacity. -/
noncomputable def ponciniTangle {V : Type} [Fintype V] {n : ℕ}
    (edges : V → V → Prop) (boundary : PonciniBoundary n → V)
    (b : ℂ) (diagram : PonciniDiagram n) : ℂ := by
  classical
  let conn := ponciniComponents edges
  letI : Fintype (Quotient conn) := Fintype.ofFinite _
  exact if diagram = {p | conn.r (boundary p.1) (boundary p.2)} then
    b ^ (Finset.univ.filter fun c : Quotient conn => ∀ v, Quotient.mk conn (boundary v) ≠ c).card
  else 0

/-- Stack generators specified by a word. Their cap and cup use columns i and i+1.
    Consecutive generators share the vertices along their glued edge. -/
def ponciniWordEdges {n k : ℕ} (word : Fin k → Fin (n - 1))
    (v w : Fin (k + 1) × Fin n) : Prop :=
  ∃ r : Fin k,
    let i := (word r).val
    (v.1 = w.1 ∧ (v.1 = r.castSucc ∨ v.1 = r.succ) ∧ v.2.val = i ∧ w.2.val = i + 1) ∨
    (v.1 = r.castSucc ∧ w.1 = r.succ ∧ v.2 = w.2 ∧ v.2.val ≠ i ∧ v.2.val ≠ i + 1)

/-- The diagram coordinate of h₀^k for h₀ = −∑ eᵢ, as in (4.69).
    The empty stack has the identity connectivity and no closed loops. -/
noncomputable def ponciniPower (n k : ℕ) (b : ℂ) (diagram : PonciniDiagram n) : ℂ :=
  (-1 : ℂ) ^ k * ∑ word : Fin k → Fin (n - 1),
    ponciniTangle (ponciniWordEdges word)
      (fun p => (if p.1 then Fin.last k else 0, p.2)) b diagram

/-- Ports 0, 1, 2, 3 of an R-element are north, east, south, west.
    The marked corners are northwest in the upper row and southwest in the lower row. -/
def ponciniTransferEdges {n : ℕ} (state : PonciniBoundary n → Bool)
    (v w : PonciniBoundary n × Fin 4) : Prop :=
  (v.1 = w.1 ∧
    if v.1.1 = state v.1 then
      (v.2 = 0 ∧ w.2 = 3) ∨ (v.2 = 2 ∧ w.2 = 1)
    else (v.2 = 0 ∧ w.2 = 1) ∨ (v.2 = 2 ∧ w.2 = 3)) ∨
  (v.1.1 = w.1.1 ∧ v.1.2.val + 1 = w.1.2.val ∧ v.2 = 1 ∧ w.2 = 3) ∨
  (v.1.1 = false ∧ w.1.1 = true ∧ v.1.2 = w.1.2 ∧
    ((v.2 = 2 ∧ w.2 = 0) ∨
     (v.1.2.val = 0 ∧ v.2 = 3 ∧ w.2 = 3) ∨
     (v.1.2.val + 1 = n ∧ v.2 = 1 ∧ w.2 = 1)))

/-- Expand the double row (4.27) using (4.26). True chooses the u e summand;
    false chooses the identity summand. The two side arcs are the identity boundaries. -/
noncomputable def ponciniTransfer (n : ℕ) (b u : ℂ) (diagram : PonciniDiagram n) : ℂ :=
  ∑ state : PonciniBoundary n → Bool,
    u ^ (Finset.univ.filter fun p => state p = true).card *
      ponciniTangle (ponciniTransferEdges state) (fun p => (p, if p.1 then 2 else 0)) b diagram

/-- u^n times β U_n(x/2) + 2 U_{n−1}(x/2) at x = u + u⁻¹. -/
noncomputable def ponciniScalar (n : ℕ) (b u : ℂ) (diagram : PonciniDiagram n) : ℂ :=
  (b * (∑ j ∈ Finset.range (n + 1), u ^ (2 * j)) +
    2 * u * (∑ j ∈ Finset.range n, u ^ (2 * j))) * ponciniPower n 0 b diagram

noncomputable def ponciniFactor (b u : ℂ) : ℂ := u * (b + 2 * u) * (2 + b * u)

/-- Least degree of a nonzero generic annihilator of h₀. Clearing denominators
    gives polynomial coefficients in β and preserves the degree in h₀. -/
noncomputable def ponciniDegree (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ p : Fin (d + 1) → ℂ[X], p (Fin.last d) ≠ 0 ∧
    ∀ (b : ℂ) (D : PonciniDiagram n),
      ∑ i, (p i).eval b * ponciniPower n i.val b D = 0}

/-- Denominator specified by the u*=0 clause of (4.87), in lowest terms.
    Equality is polynomial equality after clearing the denominator. -/
def PonciniDenominator (n : ℕ) (f : ℂ[X]) : Prop :=
  f.Monic ∧ ∃ a : Fin (ponciniDegree n - 1) → Polynomial ℂ[X],
    (∀ b : ℂ, f.eval b = 0 → ∃ i, Polynomial.map (Polynomial.evalRingHom b) (a i) ≠ 0) ∧
    ∀ (b u : ℂ) (D : PonciniDiagram n),
      f.eval b * (ponciniTransfer n b u D - ponciniScalar n b u D) =
        ponciniFactor b u * ∑ i, ((a i).eval (Polynomial.C u)).eval b *
          ponciniPower n (i.val + 1) b D

/-- The homogenized fixed term inside the parentheses in (B.23), after the
    factor u(β+2u)(2+βu) has been extracted. -/
noncomputable def ponciniFixed (n : ℕ) (b u : ℂ) (D : PonciniDiagram n) : ℂ :=
  (1 + u ^ 2) ^ (n - 3) *
    ((b * u - (1 + u ^ 2)) * ponciniPower n 1 b D + u * ponciniPower n 2 b D)

abbrev PonciniNumerators (n : ℕ) :=
  Fin (n.choose (n / 2) - 1) → Fin (n - 3) → ℂ[X]

/-- Poncini–Rasmussen, Conjecture B.3, with (B.23) homogenized via (4.37).
    The coefficient family at n=3 has an empty spectral-index range. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃! data : ℂ[X] × PonciniNumerators n,
    let (f, a) := data
    PonciniDenominator n f ∧
    (∀ b : ℂ, f.eval b = 0 → ∃ i k, (a i k).eval b ≠ 0) ∧
    ∀ (b u : ℂ) (D : PonciniDiagram n),
      f.eval b * (ponciniTransfer n b u D - ponciniScalar n b u D) =
        ponciniFactor b u *
          (f.eval b * ponciniFixed n b u D +
            ∑ i, ∑ k, (a i k).eval b * u ^ (n - 2 - k.val) * (1 + u ^ 2) ^ k.val *
              ponciniPower n (i.val + 1) b D)
