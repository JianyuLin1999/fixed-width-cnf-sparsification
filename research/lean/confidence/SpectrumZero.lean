import SpectrumIndex

/-!
# The zero endpoint and the lower bound from one column
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

theorem advantage (hr : 1 ≤ r) (ht : 0 < t) (hT : 0 < T) (strict : Bool) :
    exp (-(t*T)) ≤ worst r T t strict := by
  obtain ⟨u,hw,hf,_,hc⟩ := feasible_one hr hT.le
  refine le_trans ?_ (embed hw (model_rank r 1) hc ht hT strict)
  have hh := Profile.missing (subset_univ (column (0 : Fin 1))) u t
  rw [hf] at hh
  rw [←hh]
  refine Profile.monotone ht.le (fun v _ => hw v) (fun X _ => ?_)
  split
  · next h => simp [okay,cover_legal (column_hits r _) h]
  exact okay_nn _ _

theorem increase (hr : 1 ≤ r) (ht : 0 < t) (hT : 0 < T)
    (hL : L ≤ T) (strict : Bool) :
    worst r T t strict ≤ worst r L t strict := by
  refine csSup_le (available hr hT ht strict) ?_
  rintro y ⟨W,H,p,q,hq,hp,hp',he,hr',hc,hc',rfl⟩
  exact le_csSup (bounded _ _ _ _) ⟨W,H,p,q,hq,hp,hp',he,hr',
    fun G hg => hL.trans (hc G hg),fun h G hg => hL.trans_lt (hc' h G hg),rfl⟩

theorem zero_worst (hr : 1 ≤ r) (ht : 0 < t) (strict : Bool) :
    worst r 0 t strict = 1 := by
  apply le_antisymm
  · have ha : (outcomes r 0 t strict).Nonempty := by
      obtain ⟨y,W,H,p,q,hq,hp,hp',he,hr',hc,hc',hy⟩ := available hr one_pos ht strict
      exact ⟨y,W,H,p,q,hq,hp,hp',he,hr',
        fun G hg => zero_le_one.trans (hc G hg),
        fun h G hg => zero_lt_one.trans (hc' h G hg),hy⟩
    refine csSup_le ha ?_
    rintro y ⟨W,H,p,q,hq,hp,hp',_,_,_,_,rfl⟩
    refine (ordinary hq hp hp' H W).trans ?_
    rw [←Profile.fixed W (fun _ => q) (p/q) 1]
    exact Profile.monotone (div_nonneg hp hq.le) (fun _ _ => hq.le)
      fun X _ => by unfold okay; split <;> norm_num
  have h : Continuous (fun x => exp (-(t*x))) := by fun_prop
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have he := h.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  simp only [mul_zero,neg_zero,exp_zero] at he
  refine le_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  exact (advantage hr ht hx' strict).trans (increase hr ht hx' hx'.le strict)

theorem zero_index (hr : 1 ≤ r) : index r 0 = 1 := by
  refine le_antisymm ?_ (index_pos hr le_rfl)
  by_contra! hh
  let i : Fin (index r 0) := ⟨0,by omega⟩
  let j : Fin (index r 0) := ⟨1,hh⟩
  obtain ⟨u,hw,hf,hs,_⟩ := realize hr (le_refl (0:ℝ))
  have hl := (hs i j (by simp [i,j])).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun D _ _ => hw D))
  rw [hf] at hl
  norm_num at hl

end
end Flagship.Containers.Routing.Precision.Spectrum
