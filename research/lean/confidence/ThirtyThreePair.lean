import ThirtyThreePairStrict

/-!
# A disjoint pair of large rows at price at most eleven halves
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Failure.thirty_pair (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33)
    (hz : left W w f T J ≤ 11/2) :
    ∃ P R, RowAt f J P ∧ RowAt f J R ∧ Disjoint P R ∧ 14 ≤ P.card ∧ 12 ≤ R.card ∧
      extra W w f J R < 3/2 ∧ left W w f T P < 9/2 := by
  have cheap {S} (hs : RowAt f J S) (he : 12 ≤ S.card) : extra W w f J S < 3/2 := by
    have hh := (of_optima hw hr hc a.fam.inj ho).twelve_separated ho (a.separated.sub hs.sub.1) he
    linarith only [hh,hz,left_drop (W:=W) (w:=w) (T:=T) hs (le_refl _)]
  have cap (S) (hs : RowAt f J S) : (S.card:ℝ) ≤ 16 := by
    have hh : 2 * S.card < J.card := by exact_mod_cast a.row_half hs
    exact_mod_cast (show S.card ≤ 16 by omega)
  have big : ∃ P, RowAt f J P ∧ 14 ≤ P.card := by
    by_contra! h
    obtain ⟨v,hv,he⟩ := a.above_third ho
    have hv' := (mem_filter.mp hv).2
    have hb (S) (hs : RowAt f J S) : (S.card:ℝ) ≤ 13 := by
      exact_mod_cast Nat.le_of_lt_succ (h S hs)
    have ht := a.fam.cover hv' (b:=13) fun S hs _ => hb S hs
    rw [hn] at ht
    push_cast at ht
    linarith only [ht,hb _ hv',cheap hv' (by omega)]
  obtain ⟨P,hP,hp⟩ := big
  have hcost := cheap hP (by omega)
  have hprice : left W w f T P < 9/2 := by
    have ht := a.fam.cover hP (b:=16) fun S hs _ => cap S hs
    rw [hn] at ht
    push_cast at ht
    linarith only [ht,cap _ hP,hz,left_drop (W:=W) (w:=w) (T:=T) hP (le_refl _)]
  have opp : ∃ R, RowAt f J R ∧ Disjoint P R ∧ 12 ≤ R.card := by
    by_contra! h
    have ht := a.fam.cover hP (b:=11) fun S hs hd => by
      exact_mod_cast Nat.le_of_lt_succ (h S hs hd)
    rw [hn] at ht
    push_cast at ht
    linarith only [ht,cap _ hP,hcost]
  obtain ⟨R,hR,hd,he⟩ := opp
  exact ⟨P,R,hP,hR,hd,hp,he,cheap hR he,hprice⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
