import SeventeenGridInside
import SeventeenGridProject

/-!
# A maximum six-element row needs a nonconstant trace of size at least three
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

theorem Failure.grid_six (a : Failure W w f T J 4)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17)
    (hz : left W w f T J < 5) (hu : ∀ R, RowAt f J R → R.card ≤ 6)
    (hq : RowAt f J Q) (he : Q.card = 6)
    (hs : ∀ S, RowAt f Q S → S.card ≤ 2) : False := by
  have hx (R) (hR : RowAt f J R) (e : R.card = 6) : extra W w f J R < 2 := by
    linarith only [a.six_strict hw hr hc ho hR.sub.1 e.ge,hz,
      left_drop (W:=W) (w:=w) (T:=T) hR (le_refl _)]
  have hl : left W w f T Q < 19/6 := by
    have ht := a.fam.cover hq (b:=6) (fun R hR _ => by exact_mod_cast hu R hR)
    rw [he,hn] at ht
    push_cast at ht
    linarith only [ht,hz,left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)]
  obtain ⟨k,hk,hm⟩ := GridPair.low_label a.fam hn hu hq he (hx Q hq he)
  obtain ⟨P,hp,hd,ep,hnp⟩ := GridPair.opposite_six a.fam hn hu hq he (hx Q hq he) hk
  have hc' := GridPair.cover_all a.fam hu hq he hk hp hd hnp (hx P hp ep)
  have hb := GridPair.full_mass a.fam hu hq he hs hp hd (hx P hp ep)
  obtain ⟨i,hi⟩ := hq.ne
  let β := mass w (living W f Q \ f i)
  have hβ (j) (hj : j ∈ Q) : mass w (living W f Q \ f j) = β :=
    add_right_cancel ((joint_omitted ho hj).trans (joint_omitted ho hi).symm)
  have ht := GridPair.through a.fam hw ho hq.sub.1 (mem_sdiff.mp hk).1
    (a.separated.sub hq.sub.1) he hs hl hβ (joint_omitted ho hi).symm hc'
  have hu' := GridPair.compare_mass a.fam hu ho hq he hk hi
  linarith only [hu',hm,hb,ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
