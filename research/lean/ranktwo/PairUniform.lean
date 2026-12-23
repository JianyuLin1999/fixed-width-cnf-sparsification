import PairLift

/-!
# Transferring uniform exponential examples to either ordinary supremum
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

variable [Fintype V]

theorem inflate (h : Bip H W) (ht : 0 < t) (hT : 0 < T)
    (hq : 0 < q) (hc : Costly H (fun _ => q) T)
    {a : ℝ} (ha : t*q < a) (strict : Bool) :
    Routing.law W a (okay H) ∈ values T t strict := by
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
  have hw : Costly K (fun _ => q/m) T := by
    refine lower (fun _ => by positivity) ?_
    intro J hj
    obtain ⟨G,hg,he⟩ := project_price hm hq.le hj
    exact (hc G (to_hits hg)).trans he
  have he : ∀ _ : V × Fin m, q/m = q/m := fun _ => rfl
  have hw' : Costly (renamed e K) (fun _ => q/m) T :=
    rename_cost hw he (fun _ => by positivity) (h.clone m).base
  have hu : T < p/t*T/(q/m) := (lt_div_iff₀' (by positivity)).mpr
    (mul_lt_mul_of_pos_right hq' hT)
  have hs (G) (hg : Hits G (renamed e K)) : T < price (fun _ => p/t) G :=
    hu.trans_le (scaled_cost (by positivity) hq' hw' G hg)
  refine ⟨U.map e,renamed e K,p,p/t,div_pos hp' ht,hp'.le,(chance_top _).le,
    by field_simp,(h.clone m).rename e,fun G hg => (hs G hg).le,fun _ => hs,?_⟩
  have h₁ : ∀ _ : V × Fin m, (1:ℝ) = 1 := fun _ => rfl
  rw [Dyad.transfer (chance_top _),rename_probability (w:=fun _ => 1) e h₁,
    ←Dyad.transfer (chance_top _)]
  exact clone_law hm H W a

theorem embed (h : Bip H W) (ht : 0 < t) (hT : 0 < T)
    (hq : 0 < q) (hc : Costly H (fun _ => q) T) (strict : Bool) :
    survive H W (fun _ => q) t ≤ sSup (values T t strict) := by
  have hb : BddAbove (values T t strict) := ⟨_,universal _ _ _⟩
  have he : Continuous (fun a => Routing.law W a (okay H)) := by
    unfold Routing.law op odds
    fun_prop (disch:=intro x; positivity)
  rw [survive,constant_weight]
  have := nhdsWithin_Ioi_neBot (le_refl (t*q))
  refine le_of_tendsto (he.continuousWithinAt (x:=t*q) (s:=Set.Ioi (t*q))).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact le_csSup hb (inflate h ht hT hq hc ha strict)

end
end Flagship.Containers.Routing.Pair
