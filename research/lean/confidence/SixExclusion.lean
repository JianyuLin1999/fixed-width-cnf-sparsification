import SixLastMass
import SixTwelveBound
import SixThirteen

/-!
# The two complementary sides would cost more than one
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem final_bill (s : Sites (lost P M o) d e f g) (h₀ : ∅ ∈ lost P M o)
    (v : a.Fork P M k o e f g X) (hq : q ∈ P) (hu : rel M o q = anti {f})
    (hm : a.marked P k (P \ region P M o d)) :
    1 ≤ a.u a.J (P \ region P M o d) + a.amt P (punctured X q) := by
  refine (a.at_point v.host (b.wide.ground hq) (b.last_out s h₀ v hq hu)).trans ?_
  unfold u amt
  have h₁ : ¬ P.card ≤ 4 := by have := b.low; omega
  rw [a.lift_bill b.wide.ground (fun T => mark (punctured X q T))
    (by simp [punctured]) (by simp [punctured,h₁]),a.plus]
  refine a.less fun R hr => ?_
  by_cases h : Disjoint X R ∧ q ∈ R
  · rw [yes h]
    have hq' := mem_inter.mpr ⟨hq,h.2⟩
    have hd : Disjoint X (P ∩ R) := h.1.mono_right inter_subset_right
    by_cases hs : (P ∩ R).card ≤ 4
    · rw [yes (show punctured X q (P ∩ R) from ⟨hs,hq',hd⟩)]
      exact le_add_of_nonneg_left (mark_nn _)
    have ht : a.row P (P ∩ R) := by
      obtain ⟨i,hi,_⟩ := v.first
      exact a.trace hr b.wide.ground ⟨q,hq'⟩ (fun t =>
        disjoint_left.mp h.1 (mem_inter.mp hi).2 (t (mem_inter.mp hi).1))
    have hh := a.mem_sides.mpr ⟨ht,by omega⟩
    have he := b.large_bill s v hu hh hq' hd
    obtain ⟨Y,hy,hy',hk⟩ := hm
    have hh' := a.mem_sides.mp (b.wide.opp (b.region_mem o d))
    have hr' := (a.alternatives b.wide.host hh'.1 hh'.2 hy hy'
      (fun t => b.notP (t hk)) hr he).resolve_right
      (fun t => disjoint_left.mp h.1 v.exterior (t.symm ▸ hk))
    rw [yes hr']
    exact le_add_of_nonneg_right (mark_nn _)
  rw [no h]
  exact add_nonneg (mark_nn _) (mark_nn _)

theorem impossible : False := by
  obtain ⟨o,d,hn,hm,ho,h₀⟩ := b.blocked
  obtain ⟨e,f,g,s⟩ := choose_sites _ d (b.gap o) h₀
  obtain ⟨X,v⟩ := b.make_fork s hn ho
  obtain ⟨q,hq,hu⟩ := not_lost s.far
  have he : region P M o d ≠ P \ region P M o d := by
    obtain ⟨i,hi⟩ := (b.region_row o d).ne
    exact fun h => (mem_sdiff.mp (h ▸ hi : i ∈ P \ region P M o d)).2 hi
  linarith only [b.final_bill s h₀ v hq hu hm,b.little s h₀ v hu,
    b.fixed (b.region_mem _ _) hn,b.internal (b.region_row _ _).sub.1 sdiff_subset he]

end Outside

/-! ## Exclusion of maximum rows of size fourteen and fifteen -/

theorem no_near (b : a.Wide P) (he : 14 ≤ P.card) : False := by
  obtain ⟨M,c⟩ := b.choose_axes
  obtain ⟨Q,hq,hd,hg⟩ := a.opposite b.host (by omega)
  have hn : ¬a.J ⊆ P ∪ Q := by
    intro hs
    have h := (card_le_card hs).trans (card_union_le _ _)
    have := b.top
    have := a.fifteen hq
    have := a.size
    omega
  obtain ⟨k,hk,ht⟩ := not_subset.mp hn
  have h : a.Outside P M Q k :=
    ⟨⟨c,he⟩,hq,hd,hg,hk,fun t => ht (mem_union_left _ t),fun t => ht (mem_union_right _ t)⟩
  exact h.impossible

theorem reduce_near {n : ℕ} (hn : 13 ≤ n) (hm : a.bounded (n+1)) : a.bounded n := by
  intro P hp
  by_contra! he
  exact a.no_near ⟨hp,by omega,fun R hr => (hm _ hr).trans he⟩ (by omega)

include a in
theorem impossible : False := by
  have hm : a.bounded 15 := fun _ hp => a.fifteen hp
  have h₁ := a.reduce_near (n:=14) (by decide) hm
  have h₂ := a.reduce_near (n:=13) (by decide) h₁
  have h₃ := a.no_twelve (a.no_thirteen h₂)
  obtain ⟨P,hp,he,_⟩ := large_row a.pos a.rank a.cost a.fam.inj a.opt
    (J:=a.J) (by rw [a.size];decide) a.cap
  have := h₃ _ hp
  omega

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
