import SpectrumMixed

/-!
# The cost of one mixed purchase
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

theorem mixed_price (hw : ∀ v, 0 < w v) (B D F S : Finset V) :
    Fragments.price w (mixed B D F S) ≤
      mass w (trio B D F S) + mass w (duo D F B S) +
      mass w (duo D S B F) * mass w (duo F S B D) +
      mass w (duo D S B F) * mass w (solo F B D S) +
      mass w (duo F S B D) * mass w (solo D B F S) := by
  unfold mixed
  refine (union_bill hw _ _).trans (add_le_add ?_ (rectangle_pay hw ?_))
  · refine (union_bill hw _ _).trans (add_le_add ?_ (rectangle_pay hw ?_))
    · refine (union_bill hw _ _).trans (add_le_add ?_ (rectangle_pay hw ?_))
      · have he : (D ∩ F) \ B = trio B D F S ∪ duo D F B S := by
          ext; simp only [trio,duo,mem_sdiff,mem_union,mem_inter]; tauto
        rw [sites_price,he]
        exact mass_union hw _ _
      · rw [disjoint_left]
        simp only [duo,mem_sdiff,mem_union,mem_inter]
        tauto
    · rw [disjoint_left]
      simp only [solo,duo,mem_sdiff,mem_union,mem_inter]
      tauto
  rw [disjoint_left]
  simp only [solo,duo,mem_sdiff,mem_union,mem_inter]
  tauto

theorem mixed_bound (hw : ∀ v, 0 < w v) (hr : ranked H W 3) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hx : ¬ B ⊆ D ∪ F ∪ S) :
    1 ≤ mass w (trio B D F S) + mass w (duo D F B S) +
      mass w (duo D S B F) * mass w (duo F S B D) +
      mass w (duo D S B F) * mass w (solo F B D S) +
      mass w (duo F S B D) * mass w (solo D B F S) := by
  obtain ⟨v,hv,hn⟩ := not_subset.mp hx
  simp only [mem_union,not_or] at hn
  refine le_trans (hb.link hc hw hv _ ?_) (mixed_price hw _ _ _ _)
  constructor
  · exact fun _ he => mixed_hit (link_rank hr he)
      (link_touch hd hn.1.1 he) (link_touch hf hn.1.2 he) (link_touch hs hn.2 he)
  intro E he
  simp only [mixed,mem_union] at he
  rcases he with ((h|h)|h)|h
  · exact singles_full h
  all_goals exact rectangle_nonempty h

end
end Flagship.Containers.Routing.Precision.Spectrum
