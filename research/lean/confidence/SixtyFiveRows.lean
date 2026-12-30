import SixtyFiveCheap

/-!
# Choosing a maximal disjoint partner
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.max_disjoint (a : Family W w f T) (hp : RowAt f J P) :
    ∃ Q, RowAt f J Q ∧ Disjoint P Q ∧
      (∀ Y, RowAt f J Y → Disjoint P Y → Y.card ≤ Q.card) ∧
      (J.card:ℝ) ≤ P.card + extra W w f J P * Q.card := by
  have he : (pool W f J P).Nonempty := by
    by_contra! h
    have ht := a.gain hp
    change 1 ≤ mass w (pool W f J P) at ht
    rw [h,mass,sum_empty] at ht
    norm_num at ht
  obtain ⟨v,hv⟩ := he
  let D := J.powerset.filter (fun Y => RowAt f J Y ∧ Disjoint P Y)
  have mem (Y) (h : RowAt f J Y) (hd : Disjoint P Y) : Y ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr h.sub.1,h,hd⟩
  obtain ⟨Q,hq,hm⟩ := D.exists_max_image card
    ⟨_,mem _ (hp.neighbor hv).1 (hp.neighbor hv).2⟩
  have h := (mem_filter.mp hq).2
  exact ⟨_,h.1,h.2,fun _ hr hd => hm _ (mem _ hr hd),a.cover hp
    (fun _ hr hd => by exact_mod_cast hm _ (mem _ hr hd))⟩

theorem Failure.twenty_five {m : ℕ} (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J ≤ 20/3)
    (hn : 65 ≤ J.card) : ∃ P, RowAt f J P ∧ 25 ≤ P.card := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := a.above_third ho
  have hp := (mem_filter.mp hv).2
  have hu := a.fam.cover hp (b:=24) (fun R hR _ => by
    exact_mod_cast Nat.le_of_lt_succ (h R hR))
  have hn' : (65:ℝ) ≤ J.card := by exact_mod_cast hn
  have h₁ := seventeen_residual hw hr hc a.fam.inj ho (J:=omissions f J v) (by omega)
  have h₂ := left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)
  have hf : ((omissions f J v).card:ℝ) ≤ 24 := by
    exact_mod_cast Nat.le_of_lt_succ (h _ hp)
  linarith only [hn',hu,h₁,h₂,hz,hf]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
