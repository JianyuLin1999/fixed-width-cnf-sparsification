import PacketMesh

/-!
# The printed lower curve for every indexing of the explicit blocks
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

open Binary.Paper

def Performs (Y : Alphabet h M) (hM : 0 < M) (x α ε B : ℝ) :=
  (∀ m, ChallengeCurve (input m Y) (law m Y hM) ε x α (Real.exp (-(x*m)*Real.log B))) ∧
  ∀ P, PolyBound P → ∀ y : ℝ, 0 < y →
    ∀ᶠ m : ℕ in atTop, P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) * Real.exp (-(x*m)*Real.log B) < y

/-- Uniform in the choice of prime, generator, point embedding and message numbering. -/
def Certified (K t N : ℕ) (x α ε : ℝ) :=
  ∀ (p : ℕ) [Fact p.Prime], N < p → p ≤ 2*N →
    ∀ (γ : ZMod p) (e : Fin (N^(K+1)) → Point p K)
      (f : Fin (p^degreeCount K) → Vec p (degreeCount K)),
    IsPrimitiveRoot γ (p-1) → Injective e → Injective f →
    Performs (explicitAlphabet t γ e f) (pow_pos (Fact.out : p.Prime).pos _) x α ε (price p K)

theorem MeshPoint.certified (hw : MeshPoint K t N (δ^2) x ε)
    (hk : 10 ≤ K) (ht : 0 < t) (h₁ : 16 ≤ δ^2*t) (h₂ : 22 ≤ δ^2*(K+1:ℝ))
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1)
    (hd : 0 < δ) (hd' : δ < 1) (hl : 2*δ ≤ α) :
    Certified K t N x α ε := by
  intro p inst hp hp' γ e f hg he hf
  have hδ : δ^2 < 1 := by nlinarith
  obtain ⟨h₃,h₄,h₅⟩ := coordinates (K:=K) hw.base hp.le hp'
  have hy := (hw.field p hp.le).ready hk h₃ h₄ h₅ ht h₁ hδ hg he hf
  have hg' := hw.budget hk hx hδ h₂ hp.le
  refine ⟨fun m => hy.curve ha hu hx' hd hd' (by linarith) ?_ m,
    fun P hb y hc => absorbed hb (by omega) hg' hc⟩
  have hb : 1-α ≤ (1-δ)*(1-δ^2) := by
    have h₁ : 1-α ≤ (1-δ)*(1-δ) := by nlinarith [sq_nonneg δ]
    exact h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hd'.le))
  have hscale : 0 ≤ scale ε := by
    by_contra! hn
    have hpos : 0 < x*(1-δ^2/2) := mul_pos hx (by linarith)
    exact (Nat.cast_nonneg (α:=ℝ) (N^(K+1))).not_gt (by
      rw [Nat.cast_pow]
      exact hw.low.trans (mul_neg_of_pos_of_neg hpos hn))
  rw [Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw.high (sub_nonneg.mpr hd'.le))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x*scale ε)]


end
end Flagship.Folded
