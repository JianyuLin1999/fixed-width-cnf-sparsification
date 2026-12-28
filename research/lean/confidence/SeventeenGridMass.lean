import SeventeenGridPairs

/-!
# Incidence identities for traces of size one or two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

/-- Common omission mass of two distinct labels in a set of vertices. -/
def link (w : V → ℝ) (U : Finset V) (f : I → Finset V) (i j : I) : ℝ :=
  if i = j then 0 else mass w ((U \ f i) \ f j)

theorem link_symm (w : V → ℝ) (U : Finset V) (f : I → Finset V) (i j : I) :
    link w U f i j = link w U f j i := by
  unfold link
  rw [eq_comm (a:=i)]
  congr 2
  ext
  simp
  tauto

theorem link_zero (w : V → ℝ) (U : Finset V) (f : I → Finset V) (i : I) :
    link w U f i i = 0 := if_pos rfl

theorem link_degree (hi : i ∈ Q) (w : V → ℝ) (U : Finset V) (f : I → Finset V) :
    ∑ j ∈ Q, link w U f i j =
      ∑ v ∈ U \ f i, w v * (((omissions f Q v).card - 1 : ℕ) : ℝ) := by
  rw [←add_sum_erase Q (link w U f i) hi,link_zero,zero_add]
  have he (j) (hj : j ∈ Q.erase i) : link w U f i j = mass w ((U \ f i) \ f j) :=
    if_neg (Ne.symm (mem_erase.mp hj).1)
  rw [sum_congr rfl he,incidences (erase_subset i Q)]
  refine sum_congr rfl fun v hv => ?_
  have hx : Q.erase i ∩ omissions f Q v = (omissions f Q v).erase i := by
    ext j
    simp
  rw [hx,card_erase_of_mem (mem_omissions.mpr ⟨hi,(mem_sdiff.mp hv).2⟩)]

theorem link_degree_le (h : Family W w f T) (hi : i ∈ Q)
    (hu : ∀ v ∈ U, (omissions f Q v).card ≤ 2) :
    ∑ j ∈ Q, link w U f i j ≤ mass w (U \ f i) := by
  rw [link_degree hi]
  refine sum_le_sum fun v hv => mul_le_of_le_one_right (h.pos v) ?_
  have hh := hu v (mem_sdiff.mp hv).1
  exact_mod_cast (show (omissions f Q v).card - 1 ≤ 1 by omega)

theorem omit_count (w : V → ℝ) (f : I → Finset V) (Q : Finset I) (U : Finset V) :
    ∑ i ∈ Q, mass w (U \ f i) = ∑ v ∈ U, w v * ((omissions f Q v).card : ℝ) := by
  rw [incidences (Subset.rfl : Q ⊆ Q)]
  exact sum_congr rfl fun v _ => by
    rw [inter_eq_right.mpr (show omissions f Q v ⊆ Q from filter_subset _ _)]

theorem link_total (h : Family W w f T) (he : Q.card = 6)
    (hu : ∀ v ∈ U, 1 ≤ (omissions f Q v).card ∧ (omissions f Q v).card ≤ 2)
    (hb : ∀ i ∈ Q, mass w (U \ f i) = β) :
    total (link w U f) Q Q = 2*(6*β - mass w U) ∧ 3*β ≤ mass w U := by
  have hc : (∑ v ∈ U, w v * ((omissions f Q v).card : ℝ)) = 6*β := by
    rw [←omit_count,sum_congr rfl hb,sum_const,nsmul_eq_mul,he]
    push_cast
    rfl
  have hh : 6*β ≤ 2*mass w U := by
    rw [←hc,mass,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hu v hv).2) (h.pos v)
  refine ⟨?_,by linarith only [hh]⟩
  rw [total,sum_congr rfl (fun i hi => link_degree hi w U f)]
  have hev (i) : U \ f i = U.filter fun v => v ∉ f i := by ext; simp
  simp only [hev,sum_filter]
  rw [sum_comm,←hc,mass,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change ((omissions f Q v).card : ℝ) * _ = _
  obtain ⟨hl,hr⟩ := hu v hv
  interval_cases (omissions f Q v).card <;> norm_num
  ring

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
