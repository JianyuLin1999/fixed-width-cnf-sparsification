import PeakMark

/-!
# First moment on the event avoiding both families
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem invoked (hv : v ∈ X) (H K : Graph V) (S : Finset V) :
    okay (H ∪ K) X ≤ okay (H ∪ branch K S v) X := by
  by_cases hx : Legal (H ∪ K) X
  · have h₁ : Legal K (X ∪ X) := by
      rw [union_idempotent]
      exact fun E he => hx E (mem_union_right _ he)
    have h₂ : Legal (H ∪ branch K S v) X := by
      intro E he
      rcases mem_union.mp he with he|he
      · exact hx E (mem_union_left _ he)
      exact invokes hv h₁ E he
    simp [okay,hx,h₂]
  rw [okay,if_neg hx,okay]
  split <;> norm_num

theorem count_sum (W S : Finset V) (w : V → ℝ) (t : ℝ) (H : Graph V) :
    mean W w t (fun X => countRate w t (S ∩ X) * okay H X) =
      ∑ v ∈ S, hitRate (t*w v) *
        mean W w t (fun X => if v ∈ X then okay H X else 0) := by
  have he (X : Finset V) :
      countRate w t (S ∩ X) * okay H X =
        ∑ v ∈ S, hitRate (t*w v) * (if v ∈ X then okay H X else 0) := by
    rw [countRate,sum_mul,show S ∩ X = S.filter (· ∈ X) by ext; simp,sum_filter]
    exact sum_congr rfl (fun v _ => by split <;> simp)
  simp only [mean,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun v _ => sum_congr rfl (fun X _ => by ring))

theorem counting (hw : ∀ v, 0 < w v) (ht : 0 < t) (hs : S ⊆ W)
    (hb : ∀ v ∈ S, survive (H ∪ branch K S v) W w t ≤ B₀) :
    mean W w t (fun X => countRate w t (S ∩ X) * okay (H ∪ K) X) ≤
      t*(∑ v ∈ S, w v)*B₀ := by
  rw [count_sum,mul_sum,sum_mul]
  refine sum_le_sum fun v hv => ?_
  have hx := mul_pos ht (hw v)
  have hm : mean W w t (fun X => if v ∈ X then okay (H ∪ K) X else 0) ≤
      mean W w t (fun X => if v ∈ X then okay (H ∪ branch K S v) X else 0) := by
    refine Profile.monotone ht.le (fun u _ => (hw u).le) ?_
    intro X _
    split
    · exact invoked ‹_› _ _ _
    exact le_rfl
  have hu := (hm.trans (insert_point hw ht (hs hv) _)).trans
    (mul_le_mul_of_nonneg_left (hb v hv) (miss_low hx).le)
  refine (mul_le_mul_of_nonneg_left hu (hit_nonneg hx)).trans ?_
  rw [←mul_assoc,mul_comm (hitRate _),hit_product hx]

end
end Flagship.Containers.Routing.Precision
