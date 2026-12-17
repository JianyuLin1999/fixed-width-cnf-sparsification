import HeredityLoss
import ReachAverage

/-!
# One-point extensions with small conditional acceptance
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


def gate (H : Graph V) (W Y : Finset V) (t : ℝ) :=
  W.filter fun v => Z H W t (Y ∪ {v}) ≤ 1/8 * Z H W t Y

theorem gate_count (ht : 0 ≤ t) (hy : Legal H Y) (W : Finset V) :
    (gate H W Y t).card * chance t ≤ 16 * D H W t Y := by
  let A := (gate H W Y t).image (fun v => ({v} : Finset V))
  have hh : ∀ F ∈ A, F ⊆ W ∧ F.card = 1 := by
    rintro F hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact ⟨singleton_subset_iff.mpr (mem_filter.mp hx).1,card_singleton _⟩
  have hk : ∀ F ∈ A, Z H W t (Y ∪ F) ≤ 1/8 * Z H W t Y := by
    rintro F hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp hx).2
  have hb : ∀ F ∈ A, ∀ B ⊆ A, boost id B F (chance t) ≤ 1 := by
    intro F hf B hB
    have he : neighbors id B F ⊆ {F} := by
      intro E hE
      obtain ⟨h₁,⟨x,hx⟩⟩ := mem_filter.mp hE
      obtain ⟨u,_,rfl⟩ := mem_image.mp (hB h₁)
      obtain ⟨v,_,rfl⟩ := mem_image.mp hf
      simp only [id_eq,mem_inter,mem_singleton] at hx
      exact mem_singleton.mpr (by rw [←hx.1,←hx.2])
    unfold boost
    rcases subset_singleton_iff.mp he with h|h <;> simp [h]
  have hu := Reach.packing ht hy le_rfl hh hk hb
  rw [pow_one,mul_one] at hu
  simpa only [A,card_image_of_injective _ (singleton_injective (α:=V))] using hu

theorem gate_price (ht : 0 < t) (ht' : t ≤ 1) (hy : Legal H Y) (hq : 0 ≤ q)
    (W : Finset V) :
    (gate H W Y t).card * q ≤ 32 * (q/t) * D H W t Y := by
  have hu := gate_count ht.le hy W
  have hh := mul_le_mul_of_nonneg_left (chance_half ht.le ht')
    (Nat.cast_nonneg (α:=ℝ) (gate H W Y t).card)
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_right hh hq,mul_le_mul_of_nonneg_right hu hq]

end
end Flagship.Containers.Routing.Sprinkle.Heredity
