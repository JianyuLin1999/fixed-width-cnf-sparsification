import QuadDozenCount
import QuadDozenUnion

/-!
# The donors opposite a sixteen-row cannot all have size at most twelve
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S : Finset I} {i j k : I}

open QuadDozen

theorem Failure.quad_dozen (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : Q.card = 16) (hx : extra W w f J Q < 3/2)
    (hu : ∀ P, RowAt f J P → Disjoint Q P → P.card ≤ 12)
    (hl : ∀ P, RowAt f J P → Disjoint Q P → left W w f T P < 9/2) : False := by
  have h := of_optima hw hr hc a.fam.inj ho
  have hN : (J \ Q).card = 17 := by rw [card_sdiff_of_subset hq.sub.1,hn,he]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (J \ Q).card by omega)
  obtain ⟨P,hp,dp,ep,_⟩ := QuadDozen.through h hq hN hx hu hi
  obtain ⟨j,hj,hjp⟩ := not_subset.mp (show ¬ J \ Q ⊆ P from by
    intro hh
    have := card_le_card hh
    omega)
  obtain ⟨R,hR,dR,eR,hjr⟩ := QuadDozen.through h hq hN hx hu hj
  have cp {S} (hs : RowAt f J S) (ds : Disjoint Q S) :=
    covers a ho hn hz hq he hx hp dp ep (hl _ hp dp) hs ds
  have cr {S} (hs : RowAt f J S) (ds : Disjoint Q S) :=
    covers a ho hn hz hq he hx hR dR eR (hl _ hR dR) hs ds
  have hpR := cp hR dR (by omega) (fun h => hjp (h.symm ▸ hjr))
  obtain ⟨F,hF,eF,ht⟩ := fifteen (D:=fun S => RowAt f J S ∧ Disjoint Q S)
    hN ep eR hpR (fun _ h => contained h.1 h.2) (fun _ h => hu _ h.1 h.2)
    (fun _ _ h h' => eighthalf a hn h.1 h'.1)
    (fun _ h e np nr => ⟨cp h.1 h.2 e np.symm,cr h.1 h.2 e nr.symm⟩)
  have hh := h.row_test hq (hF.trans sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hF h')).2 h)
    (k:=10) (fun _ h d => ht _ ⟨h,d⟩)
  rw [eF] at hh
  push_cast at hh
  linarith only [hh,hx]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
