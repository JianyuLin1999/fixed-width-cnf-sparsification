import TinyLog

/-!
# Uniform minimax law, analytic profile and second-order expansion for adaptive edge deletion
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def precision (j : ℕ) (p e : ℝ) := 2*(p*j)^2+24*e*(p*j^2)

def LawAt (j : ℕ) (e p v : ℝ) : Prop :=
  0 < v ∧
  |Real.log v - Real.log (envelope 1 p j)| ≤ precision j p e ∧
  |Real.log v + j*area (p*j)| ≤ precision j p e + 2*(p*j) ∧
  |Real.log v + second p j| ≤ precision j p e + 2*j*(p*j)^3

def EdgeProfile (j : ℕ) (δ c : ℝ) (H : Graph n 2) : Prop :=
  (layer j H).Nonempty ∧
  (∀ m : ℕ, available n m*j ≤ δ →
    LawAt j (price c (scale 2 n)) (available n m) (survivor H j m)) ∧
  (∀ k : ℕ, 0 < k → 1/(k:ℝ)*j ≤ δ →
    0 < survivor H j (reciprocalBudget n k) ∧
    |Real.log (survivor H j (reciprocalBudget n k)) -
      Real.log (envelope 1 (1/(k:ℝ)) j)| ≤ 2*price c (scale 2 n))

theorem combined_prices (hn : 0 < n) (hr : 0 ≤ scale 2 n)
    (hj : 2 ≤ j) (hj' : (j:ℝ) ≤ 2*scale 2 n) (hu : Moon j δ c H) (hv : Colorable j c H)
    (hp : Precise 2 j Z H) (hz : 256 ≤ Z) (hδ : δ ≤ 1/4) (hδ' : 16*δ ≤ c)
    (hZ : Z⁻¹ ≤ price a (scale 2 n)) (ha : 0 < a) (hc : 4*a ≤ c)
    (he : price a (scale 2 n) ≤ 1/32) :
    EdgeProfile j δ a H := by
  let e := price a (scale 2 n)
  have h₀ : 0 < e := price_pos _ _
  have h₁ : price (c/2) (scale 2 n) ≤ e := decay_mono hr (by linarith)
  have h₂ : price (c/2) (scale 2 n) ≤ e*e := by
    apply le_trans (decay_mono hr (show a+a ≤ c/2 by linarith))
    unfold e price
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₃ : price (c/2) (scale 2 n) ≤ 1/2 := h₁.trans (by unfold e;linarith)
  refine ⟨hu.1,?_,?_⟩
  · intro m hw
    have hq : 0 ≤ available n m := by unfold available; positivity
    have ht : available n m*j ≤ 1/2 := by linarith
    have hh : 0 < survivor H j m ∧
        |Real.log (survivor H j m) - Real.log (envelope 1 (available n m) j)| ≤
        precision j (available n m) e := by
      rcases le_total (available n m*j^2) e with h|h
      · obtain ⟨h₄,h₅⟩ := hp.tiny_log hz hj hn hu.1 hZ he h ht
        exact ⟨h₄,h₅.trans (le_add_of_nonneg_left (by positivity))⟩
      obtain ⟨hl,hr'⟩ := control_uniform hn hu hv (by linarith) hw
      obtain ⟨h₄,h₅⟩ := price_log hr hj' hq ht (by linarith) h₃ (by positivity) hl hr'
      refine ⟨h₄,h₅.trans (add_le_add le_rfl ?_)⟩
      have hh := h₂.trans (mul_le_mul_of_nonneg_left h h₀.le)
      linarith only [hh,price_pos (c/2) (scale 2 n)]
    exact ⟨hh.1,hh.2,rectangle hq ht hh.2⟩
  intro k hk hw
  obtain ⟨hl,ht⟩ := abs_le.mp (control_reciprocal hn hu hv (by linarith) hk hw)
  have h₄ := price_log (p:=1/(k:ℝ)) (x:=survivor H j (reciprocalBudget n k))
    hr hj' (by positivity) (by linarith) (by linarith) h₃ (le_refl (0:ℝ))
    (by linarith) (by rw [Real.exp_zero];linarith)
  exact ⟨h₄.1,h₄.2.trans (by change _ ≤ 2*e;linarith)⟩

end
end Typical.Survival
