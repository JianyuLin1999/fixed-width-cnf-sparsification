import ClockTrial

/-!
# Selecting the law and its support
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

section
theorem cont_avg {A : Type v} [TopologicalSpace A]
    (W : Finset V) (p : V → ℝ) {F : A → Finset V → ℝ}
    (h : ∀ X, Continuous (fun x => F x X)) :
    Continuous (fun x => avg W p (F x)) := by
  unfold avg
  exact continuous_finsetSum _ (fun X _ => continuous_const.mul (h X))

theorem cont_ent {A : Type v} [TopologicalSpace A]
    (W : Finset V) (p : V → ℝ) {F : A → Finset V → ℝ}
    (h : ∀ X, Continuous (fun x => F x X)) :
    Continuous (fun x => ent W p (F x)) := by
  unfold ent ex
  exact cont_avg W p (F:=fun x X => F x X * log (F x X))
    (fun X => continuous_mul_log.comp (h X))

variable [DecidableEq V]

theorem cont_action (W : Finset V) (P p : V → ℝ) (K : Graph V) :
    Continuous (action W P p K) := by
  have h₁ : Continuous (ent W p) :=
    cont_ent W p (F:=fun f => f) (fun X => continuous_apply X)
  have h₂ : Continuous (fun f => ent W (p*eighth) (proj W p eighth f)) := by
    apply cont_ent
    intro X
    exact cont_avg W (remProb p (p*eighth)) (F:=fun (f : Finset V → ℝ) Y => f (X ∪ Y)) (fun Y => continuous_apply _)
  exact (h₁.sub (continuous_const.mul h₂)).add continuous_const

def box (W : Finset V) (p : V → ℝ) (K : Graph V) :=
  (Set.univ.pi (fun X => Set.Icc (0:ℝ) (if X ∈ K then 1/cell W p X else 0))) ∩
    {f | avg W p f = 1}

theorem box_compact (W : Finset V) (p : V → ℝ) (K : Graph V) :
    IsCompact (box W p K) := by
  apply IsCompact.inter_right (isCompact_univ_pi (fun X => isCompact_Icc))
  exact isClosed_eq (cont_avg W p (F:=fun f => f) (fun X => continuous_apply X)) continuous_const

theorem box_trial (ht : Room P p) (hk : IdealOn W K) (h : f ∈ box W p K) :
    Trial W P p K f := by
  have hx := Set.mem_univ_pi.mp h.1
  refine ⟨ht,hk,⟨ht.hp,ht.lt,(fun X _ => (hx X).1),h.2⟩,?_⟩
  intro X _ hu
  by_contra hn
  have hv := (hx X).2
  rw [if_neg hn] at hv
  exact (not_le.mpr hu) hv
end

section
theorem ent_congr (h : ∀ X ⊆ W, f X = g X) (p : V → ℝ) :
    ent W p f = ent W p g :=
  avg_congr (fun X hx => by dsimp only; rw [h X hx]) p

theorem Density.bound (hf : Density W p f) (hx : X ⊆ W) :
    f X ≤ 1 / cell W p X := by
  have hh : cell W p X * f X ≤ avg W p f :=
    single_le_sum (f:=fun Y => cell W p Y * f Y) (s:=W.powerset)
      (fun Y hy => mul_nonneg (cell_pos hf.pos hf.small _ _).le
        (hf.nn _ (mem_powerset.mp hy))) (mem_powerset.mpr hx)
  rwa [le_div_iff₀' (cell_pos hf.pos hf.small _ _),←hf.one]

variable [DecidableEq V]

theorem action_congr (h : ∀ X ⊆ W, f X = g X) (P p : V → ℝ) (K : Graph V) :
    action W P p K f = action W P p K g := by
  unfold action
  rw [ent_congr h]
  have he : ∀ X ⊆ W, proj W p eighth f X = proj W p eighth g X :=
    fun _ hx => avg_congr (fun _ hy => h _ (union_subset hx hy)) _
  rw [ent_congr he]

theorem in_box (ht : Trial W P p K f) :
    ∃ g ∈ box W p K, action W P p K g = action W P p K f := by
  let g := fun X => if X ∈ K then f X else 0
  have he : ∀ X ⊆ W, g X = f X := by
    intro X hx
    by_cases hm : X ∈ K
    · simp [g,hm]
    have hn : f X = 0 := le_antisymm (le_of_not_gt fun h => hm (ht.inside _ hx h))
      (ht.prob.nn _ hx)
    simp [g,hn]
  refine ⟨g,⟨Set.mem_univ_pi.mpr ?_,(avg_congr he p).trans ht.prob.one⟩,action_congr he _ _ _⟩
  intro X
  by_cases hx : X ∈ K
  · rw [if_pos hx,he X (ht.ideal.ground hx)]
    exact ⟨ht.prob.nn _ (ht.ideal.ground hx),ht.prob.bound (ht.ideal.ground hx)⟩
  simp [g,hx]

theorem local_min (ht : Room P p) (hk : IdealOn W K) :
    ∃ f, Trial W P p K f ∧ ∀ g, Trial W P p K g →
      action W P p K f ≤ action W P p K g := by
  obtain ⟨g,hg,_⟩ := in_box (initial_trial ht hk).1
  obtain ⟨f,hf,hm⟩ := (box_compact W p K).exists_isMinOn ⟨g,hg⟩
    (cont_action W P p K).continuousOn
  refine ⟨f,box_trial ht hk hf,fun l hl => ?_⟩
  obtain ⟨u,hu,he⟩ := in_box hl
  rw [←he]
  exact hm hu
end

section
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

theorem mass_strict (hp : 0 ≺ p) (hp' : p ≺ 1) (hk : IdealOn W K)
    (ha : G ⊆ K) (hx : X ∈ K) (hn : X ∉ G) : mass W p G < mass W p K := by
  refine avg_strict hp hp' ?_ (hk.ground hx) (by simp [Erasure.mark,hx,hn])
  intro Y _
  by_cases hy : Y ∈ G
  · simp [Erasure.mark,hy,ha hy]
  simpa only [Erasure.mark,hy,if_false] using Erasure.mark_nn K Y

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
  have h₀ := ht.times.ref_pos
  have h₁ := ht.times.ref_lt
  have hs := log_lt_log (mass_pos hg h₀ h₁) (mass_strict h₀ h₁ ht.ideal hG hx hX)
  have hu := ht.least hG ⟨ht.times,hg,ht.prob,hi⟩
  unfold action at hu
  linarith
end

end
end Flagship.Containers.Routing.Vertex
