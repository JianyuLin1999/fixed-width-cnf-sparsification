import PairLift
import PeakSupremum

/-!
# Uniform samples at any fixed positive time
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

theorem bounded (r : ℕ) (T t : ℝ) (strict : Bool) : BddAbove (outcomes r T t strict) := by
  refine ⟨1,?_⟩
  intro y hy
  obtain ⟨W,H,p,q,hq,hp,hp',_,_,_,_,rfl⟩ := hy
  refine (ordinary hq hp hp' H W).trans ?_
  rw [←Profile.fixed W (fun _ => q) (p/q) 1]
  exact Profile.monotone (div_nonneg hp hq.le) (fun _ _ => hq.le)
    fun X _ => by unfold okay; split <;> norm_num

variable [Fintype V]

theorem inflate_uniform (h : ranked H W r) (ht : 0 < t) (hT : 0 < T)
    (hq : 0 < q) (hc : Costly H (fun _ => q) T)
    {a : ℝ} (ha : t*q < a) (strict : Bool) :
    Routing.law W a (okay H) ∈ outcomes r T t strict := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨m,hm,_,hp⟩ := Window.trials ((mul_pos ht hq).trans hb) hb' hq zero_lt_one
  let p := chance (a/m)
  have hh : t*(q/m) < p := by
    rw [←mul_div_assoc]
    exact (div_lt_div_of_pos_right hb (by positivity)).trans_le hp
  have hp' : 0 < p := (mul_pos ht (by positivity : 0 < q/m)).trans hh
  have hq' : q/m < p/t := (lt_div_iff₀' ht).mpr hh
  let e : V × Fin m ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans
    ⟨Fin.val,Fin.val_injective⟩
  let K := blow H m
  let U := W ×ˢ (univ : Finset (Fin m))
  have hclone : ranked K U r := fun _ hj => within hj h
  have hw : Costly K (fun _ => q/m) T := by
    refine lower (fun _ => by positivity) ?_
    intro J hj
    obtain ⟨G,hg,he⟩ := project_price hm hq.le hj
    exact (hc G (to_hits hg)).trans he
  have he : ∀ _ : V × Fin m, q/m = q/m := fun _ => rfl
  have hw' : Costly (renamed e K) (fun _ => q/m) T :=
    rename_cost hw he (fun _ => by positivity) hclone.base
  have hu : T < p/t*T/(q/m) := (lt_div_iff₀' (by positivity)).mpr
    (mul_lt_mul_of_pos_right hq' hT)
  have hs (G) (hg : Hits G (renamed e K)) : T < price (fun _ => p/t) G :=
    hu.trans_le (Pair.scaled_cost (by positivity) hq' hw' G hg)
  refine ⟨U.map e,renamed e K,p,p/t,div_pos hp' ht,hp'.le,(chance_top _).le,
    by field_simp,rename_rank hclone e,
    fun G hg => by simpa only [Fragments.price,prod_const] using (hs G (to_hits hg)).le,
    fun _ G hg => by simpa only [Fragments.price,prod_const] using hs G (to_hits hg),?_⟩
  have h₁ : ∀ _ : V × Fin m, (1:ℝ) = 1 := fun _ => rfl
  rw [Dyad.transfer (chance_top _),rename_probability (w:=fun _ => 1) e h₁,
    ←Dyad.transfer (chance_top _)]
  exact (Pair.clone_law hm H W a).symm

theorem embed_uniform (h : ranked H W r) (ht : 0 < t) (hT : 0 < T)
    (hq : 0 < q) (hc : Costly H (fun _ => q) T) (strict : Bool) :
    survive H W (fun _ => q) t ≤ sSup (outcomes r T t strict) := by
  have hb : BddAbove (outcomes r T t strict) := bounded r T t strict
  have he : Continuous (fun a => Routing.law W a (okay H)) := by
    unfold Routing.law op odds
    fun_prop (disch:=intro x; positivity)
  rw [survive,constant_weight]
  have := nhdsWithin_Ioi_neBot (le_refl (t*q))
  refine le_of_tendsto (he.continuousWithinAt (x:=t*q) (s:=Set.Ioi (t*q))).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact le_csSup hb (inflate_uniform h ht hT hq hc ha strict)

end
end Flagship.Containers.Routing.Precision.Spectrum
