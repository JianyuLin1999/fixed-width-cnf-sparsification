import SoftLimit

/-!
# A rate larger than one forces a cheap star through each edge
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

theorem vertex_sum (hb : Based H W) (hq : 0 < q) (hw : 0 < w) (E : Finset V) :
    ∑ v ∈ E, fee q H {v} ≤ kernel H q w E := by
  let f (v : V) := ({v} : Finset V)
  have hi : E.image f ⊆ E.powerset.erase ∅ := by
    intro F hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact mem_erase.mpr ⟨singleton_ne_empty _,mem_powerset.mpr (singleton_subset_iff.mpr hv)⟩
  unfold kernel
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi (fun T _ _ =>
    div_nonneg (Half.cost_nn (Traces.based hb T) hq.le) (pow_nonneg hw.le _))) hw.le)
  rw [sum_image (show Set.InjOn f E from fun _ _ _ _ h => singleton_inj.mp h),mul_sum]
  exact le_of_eq (sum_congr rfl (fun v _ => by simp [f,mul_div_cancel₀ _ hw.ne']))

theorem cheap_vertex (hb : Based H W) (ht : Twin H) (he : E ∈ H)
    (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hp : Pass H W q a c) :
    ∃ v ∈ E, c * fee q H {v} ≤ q := by
  have h := hp E (hb E he).2
  rw [ht.pivot he] at h
  have hh := (mul_le_mul_of_nonneg_left (vertex_sum hb hq
    (show 0 < odds a from sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)) E) hc.le).trans h
  rw [mul_sum,mul_comm q,←nsmul_eq_mul,←sum_const] at hh
  by_contra! hn
  exact (sum_lt_sum_of_nonempty (hb E he).1 hn).not_ge hh

theorem large_tests (hq : 0 < q) (hc : 1 < c)
    (hp : c*fee q H {v} ≤ q) (hg : Covers G (through H {v}))
    (he : bill q G = fee q H {v}) : ∀ S ∈ G, 2 ≤ S.card := by
  intro S hs
  have h := card_pos.mpr (hg.2 S hs).1
  by_contra! hn
  have h₁ : S.card = 1 := by omega
  have h₂ : q ≤ fee q H {v} := by
    rw [←he,bill_sum]
    have hh := single_le_sum (f:=fun T => q^T.card) (fun _ _ => by positivity) hs
    simpa only [h₁,pow_one] using hh
  exact (lt_irrefl q) ((lt_mul_of_one_lt_left hq hc).trans_le
    ((mul_le_mul_of_nonneg_left h₂ (by linarith)).trans hp))

end
end Flagship.Containers.Routing.Soft.Families
