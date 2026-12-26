import SplitPool

/-!
# Counting unit charges on an arbitrary set of labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem incidences (hs : Q ⊆ J) :
    (∑ i ∈ Q, mass w (U \ f i)) =
      ∑ v ∈ U, w v * ((Q ∩ omissions f J v).card : ℝ) := by
  have eq (i : I) : U \ f i = U.filter fun v => v ∉ f i := by ext; simp
  simp only [mass,eq,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have he : Q ∩ omissions f J v = Q.filter fun i => v ∉ f i := by
    ext i
    simp only [mem_inter,mem_omissions,mem_filter]
    exact and_congr_right fun hi => and_iff_right (hs hi)
  rw [he,←sum_boole,mul_sum]
  simp only [mul_ite,mul_one,mul_zero]

theorem Family.count (h : Family W w f T) (hp : RowAt f J P)
    (hs : Q ⊆ J) (hd : Disjoint P Q) :
    (Q.card : ℝ) ≤ ∑ v ∈ pool W f J P, w v * ((Q ∩ omissions f J v).card : ℝ) := by
  rw [←incidences hs]
  calc
    _ = ∑ _i ∈ Q, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [pool_charge (hs hi)]
      exact h.charge hp (hs hi) (fun hu => disjoint_left.mp hd hu hi)

theorem Family.cover (h : Family W w f T) (hp : RowAt f J P)
    (hb : ∀ Q, RowAt f J Q → Disjoint P Q → (Q.card : ℝ) ≤ b) :
    (J.card : ℝ) ≤ P.card + extra W w f J P*b := by
  have h₁ := h.count hp (Q:=J \ P) sdiff_subset
    (disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp hh).2 hi)
  rw [card_sdiff_of_subset hp.sub.1,Nat.cast_sub (card_le_card hp.sub.1)] at h₁
  have h₂ : ((J.card:ℝ)-P.card) ≤ extra W w f J P*b := by
    refine h₁.trans ?_
    rw [show extra W w f J P = mass w (pool W f J P) from rfl,mass,sum_mul]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (h.pos v)
    obtain ⟨hr,hd⟩ := hp.neighbor hv
    refine le_trans ?_ (hb _ hr hd)
    exact_mod_cast card_le_card inter_subset_right
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
