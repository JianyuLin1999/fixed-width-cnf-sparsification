import VaryCut

/-!
# Choosing an inner ideal and proving full projected support
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem select_trial (ht : Trial W P p K f) :
    ∃ G g, G ⊆ K ∧ Chosen W P p G g ∧ action W P p G g ≤ action W P p K f := by
  let family := K.powerset.filter (IdealOn W)
  have hk : K ∈ family := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ht.ideal⟩
  have hs : ∀ G : Graph V, ∃ l, G ∈ family → Trial W P p G l ∧
      ∀ g, Trial W P p G g → action W P p G l ≤ action W P p G g := by
    intro G
    by_cases hg : G ∈ family
    · obtain ⟨l,hl⟩ := local_min ht.times (mem_filter.mp hg).2
      exact ⟨l,fun _ => hl⟩
    exact ⟨f,fun h => (hg h).elim⟩
  choose u hu using hs
  obtain ⟨G,hg,hmin⟩ := exists_min_image family (fun G => action W P p G (u G)) ⟨K,hk⟩
  have hG := mem_powerset.mp (mem_filter.mp hg).1
  refine ⟨G,u G,hG,⟨(hu _ hg).1,?_⟩,(hmin K hk).trans ((hu _ hk).2 f ht)⟩
  intro L l hl ht'
  have hL : L ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (hl.trans hG),ht'.ideal⟩
  exact (hmin L hL).trans ((hu _ hL).2 l ht')

theorem mass_strict (hp : 0 < p) (hp' : p < 1) (hk : IdealOn W K)
    (ha : G ⊆ K) (hx : X ∈ K) (hn : X ∉ G) : mass W p G < mass W p K := by
  refine avg_strict hp hp' ?_ (hk.ground hx) (by simp [mark,hx,hn])
  intro Y _
  by_cases hy : Y ∈ G
  · simp [mark,hy,ha hy]
  simpa only [mark,hy,if_false] using mark_nn K Y

theorem Chosen.full (ht : Chosen W P p K f) (hx : X ∈ K) :
    0 < proj W p eighth f X := by
  let G := K.filter (fun Y => 0 < proj W p eighth f Y)
  have hi : Inside W G f := fun Y hy hh => mem_filter.mpr
    ⟨ht.inside _ hy hh,proj_above ht.prob e_lt hy Subset.rfl hh⟩
  have hg : IdealOn W G := by
    have hl : 0 < avg W p f := by rw [ht.prob.one]; norm_num
    obtain ⟨T,hT,ht'⟩ := avg_witness ht.prob.pos ht.prob.small hl
    refine ⟨mem_filter.mpr ⟨ht.ideal.empty,proj_above ht.prob e_lt hT (empty_subset _) ht'⟩,
      fun Y hy => ht.ideal.ground (mem_filter.mp hy).1,?_⟩
    intro Y Z hzy hy
    obtain ⟨hy,hu⟩ := mem_filter.mp hy
    obtain ⟨S,hs,hys,hh⟩ := proj_below ht.prob e_lt (ht.ideal.ground hy) hu
    exact mem_filter.mpr ⟨ht.ideal.lower hzy hy,proj_above ht.prob e_lt hs (hzy.trans hys) hh⟩
  have hG : G ⊆ K := filter_subset _ _
  by_contra hn
  have hX : X ∉ G := fun h => hn (mem_filter.mp h).2
  have h₀ : 0 < P/16 := by linarith [ht.times.pos]
  have h₁ : P/16 < 1 := by linarith [ht.times.small]
  have hs := log_lt_log (mass_pos hg h₀ h₁) (mass_strict h₀ h₁ ht.ideal hG hx hX)
  have hu := ht.least hG ⟨ht.times,hg,ht.prob,hi⟩
  unfold action at hu
  linarith

end
end Flagship.Containers.Routing.Erasure
