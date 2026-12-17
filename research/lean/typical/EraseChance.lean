import PredictNext

/-!
# Averaging a rooted polynomial after deleting one of the old vertices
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


def remain (i : ℕ) (Y : Point n) := (↑(i-Y.card):ℝ)/i

theorem remain_le (i : ℕ) (Y : Point n) : |remain i Y| ≤ 1 := by
  have hh : ((i-Y.card:ℕ):ℝ) ≤ i := Nat.cast_le.mpr (by omega)
  rw [remain,abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ hh (by positivity)

theorem erase_hits (p : Point n → ℝ) (r : ℕ) (X : Point n) (v : Fin n) :
    ∑ Y ∈ short r (X.erase v), p Y =
      ∑ Y ∈ short r X, if v ∉ Y then p Y else 0 := by
  rw [←sum_filter]
  congr 1
  ext Y
  simp only [mem_short,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.trans (erase_subset _ _),h.2⟩,
    fun hv => (mem_erase.mp (h.1 hv)).1 rfl⟩,fun h => ⟨fun _ hy =>
      mem_erase.mpr ⟨by rintro rfl;exact h.2 hy,h.1.1 hy⟩,h.1.2⟩⟩

theorem erase_mean (p : Point n → ℝ) (r : ℕ) (hx : X.card = i) :
    (avg X fun v => ∑ Y ∈ short r (X.erase v), p Y) =
      ∑ Y ∈ short r X, remain i Y * p Y := by
  simp only [erase_hits,avg]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun Y hy => ?_
  have he : X.filter (fun v => v ∉ Y) = X \ Y := by ext v; simp
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset (mem_short.mp hy).1,hx,remain,
    div_mul_eq_mul_div]

def shiftBack (φ : Point n → ℝ) (X : Point n) := avg X fun v => φ (X.erase v)

theorem erase_shift (H : Graph n 2) (ψ : Point n → ℝ) (r : ℕ) (hx : X.card = i)
    {v : Fin n} (hv : v ∉ X) :
    (avg X fun u => expansion ψ (r+1) (insert v (X.erase u))) -
      shiftBack (predict H ψ r) X = fluct H ψ (remain i) r X v := by
  rw [shiftBack,←avg_sub]
  refine Eq.trans (avg_congr fun u _ => predict_error H ψ r
    (show v ∉ X.erase u from fun h => hv (mem_erase.mp h).2)) ?_
  simp only [fluct,one_mul]
  exact erase_mean (fun Y => shake H ψ Y v) r hx

end
end Typical.Survival
