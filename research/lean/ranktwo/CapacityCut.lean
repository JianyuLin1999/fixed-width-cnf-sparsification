import CapacityExchange

/-!
# A cut attaining the maximum for real-valued capacities
-/
namespace Flagship.Containers.Routing.Capacity
open Finset
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b : J → ℝ} {c f g : I → J → ℝ}
variable {i k : I} {j : J} {x y : ℝ}

/-- Cut across all rows which have slack at some optimum. A column joined
to those rows by a slack entry must be full and receives all its load there. -/
theorem cut [DecidableEq I] [DecidableEq J] (hf : Best L R a b c f) :
    ∃ A ⊆ L, ∃ B ⊆ R, value L R f =
      (∑ i ∈ L \ A, a i) + (∑ j ∈ B, b j) + ∑ i ∈ A, ∑ j ∈ R \ B, c i j := by
  let A := L.filter (Loose L R a b c)
  let B := R.filter (fun j => ∃ i ∈ A, f i j < c i j)
  have hA : A ⊆ L := filter_subset _ _
  have hB : B ⊆ R := filter_subset _ _
  have h₁ : ∀ i ∈ L \ A, ∑ j ∈ R, f i j = a i := by
    intro i hi
    obtain ⟨hil,hin⟩ := mem_sdiff.mp hi
    exact (hf.1.2.1 i hil).eq_or_lt.resolve_right fun h =>
      hin (mem_filter.mpr ⟨hil,f,hf,h⟩)
  have h₂ : ∀ j ∈ B, ∑ i ∈ A, f i j = b j := by
    intro j hj
    obtain ⟨hjr,i,hia,hu⟩ := mem_filter.mp hj
    obtain ⟨he,h⟩ := close hf (hA hia) hjr (mem_filter.mp hia).2 hu
    rw [←he]
    apply sum_subset hA
    intro k hk hn
    exact (show 0 ≤ f k j from hf.1.1.1 k j).eq_or_lt.resolve_right
      (fun hp => hn (mem_filter.mpr ⟨hk,h k hk hp⟩)) |>.symm
  have h₃ : ∀ i ∈ A, ∑ j ∈ R \ B, f i j = ∑ j ∈ R \ B, c i j := by
    intro i hi
    apply sum_congr rfl
    intro j hj
    obtain ⟨hjr,hjn⟩ := mem_sdiff.mp hj
    exact (hf.1.1.2 i j).eq_or_lt.resolve_right fun h =>
      hjn (mem_filter.mpr ⟨hjr,i,hi,h⟩)
  have he : ∀ i ∈ A, (∑ j ∈ R, f i j) =
      (∑ j ∈ B, f i j) + ∑ j ∈ R \ B, c i j := by
    intro i hi
    rw [←h₃ i hi,add_comm,sum_sdiff hB]
  refine ⟨A,hA,B,hB,?_⟩
  unfold value
  rw [←sum_sdiff hA (f:=fun i => ∑ j ∈ R, f i j),
    sum_congr rfl h₁, sum_congr rfl he, sum_add_distrib,
    sum_comm (s:=A) (t:=B),sum_congr rfl h₂,add_assoc]

end
end Flagship.Containers.Routing.Capacity
