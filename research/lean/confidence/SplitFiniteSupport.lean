import SplitFiniteTrim
import SplitFiniteReduce

/-!
# The nonconstant support of a reduced failure has less than twice its budget
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem ReducedFailure.used (r : ReducedFailure W w f T J m k) {v : V}
    (hv : v ∈ supportRows W w f J) :
    J.card < 2*(J.filter fun i => v ∈ f i).card := by
  obtain ⟨_,_,⟨i,hi,hvi⟩,j,hj,hvj⟩ := mem_filter.mp hv
  have hp : RowAt f J (omissions f J v) :=
    ⟨⟨filter_subset _ _,fun h' => (mem_omissions.mp (h' hi)).2 hvi⟩,
      ⟨j,mem_omissions.mpr ⟨hj,hvj⟩⟩,v,rfl⟩
  have hr := r.rare _ hp
  unfold omissions at hr
  have he := card_filter_add_card_filter_not (s:=J) (fun i => v ∈ f i)
  omega

theorem ReducedFailure.active (r : ReducedFailure W w f T J m k)
    (h : Family W w f T) (hf : ∀ i ∈ J, f i ⊆ W) :
    (supportRows W w f J).Nonempty := by
  have hc : 1 < J.card := by rw [r.labels]; exact Nat.lt_add_of_pos_left (by positivity)
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hc
  have hs := r.sep i hi j hj hn
  rw [←h.positive_mass] at hs
  by_contra he
  have ht : ((f i \ f j).filter fun v => 0 < w v) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨v,hv⟩
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
    exact he ⟨v,mem_filter.mpr ⟨hf _ hi hvi,hp,⟨_,hi,hvi⟩,_,hj,hvj⟩⟩
  rw [ht,mass,sum_empty] at hs
  norm_num at hs

/-- Count point-label incidences by columns and then by rows. -/
theorem ReducedFailure.support_mass (r : ReducedFailure W w f T J m k)
    (h : Family W w f T) (hf : ∀ i ∈ J, f i ⊆ W) :
    mass w (supportRows W w f J) < 2*(m+1-1/(k:ℝ)) := by
  let U := supportRows W w f J
  have hc : 0 < J.card := by rw [r.labels];positivity
  have ht (i : I) (hi : i ∈ J) :
      (∑ v ∈ U, if v ∈ f i then w v else 0) ≤ m+1-1/(k:ℝ) := by
    rw [←sum_filter]
    have he : U.filter (fun v => v ∈ f i) = trimRows W w f J ⟨i,hi⟩ := by
      ext v
      simp [trimRows,U,and_comm]
    rw [he]
    exact (h.trim_cost _).trans r.cost
  have hu (v : V) (hv : v ∈ U) :
      w v * J.card < 2 * (∑ i ∈ J, if v ∈ f i then w v else 0) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have he : (J.card:ℝ) < 2*(J.filter fun i => v ∈ f i).card := by
      exact_mod_cast r.used hv
    linarith [mul_lt_mul_of_pos_left he (mem_filter.mp hv).2.1]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (J.card:ℝ) by positivity)
  change mass w U * J.card < _
  rw [mass,sum_mul]
  refine (sum_lt_sum_of_nonempty (r.active h hf) hu).trans_le ?_
  rw [←mul_sum,sum_comm]
  have he := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at he
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
