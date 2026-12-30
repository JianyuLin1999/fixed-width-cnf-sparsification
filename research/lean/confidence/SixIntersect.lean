import SixCrossing

/-!
# Consequences of a disjoint pair of twelve-rows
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

/-- The local conclusions needed for each twelve-row. -/
def localTwelve : Prop := ∀ P, a.row a.J P → P.card = 12 →
  a.pairs P ∧ 7 ≤ a.β P + a.z P ∧
  (a.z P < 4 + 1/11 → 7 + a.eights P / 2 ≤ a.β P + a.z P)

/-- The cheaper pool is the pool of Q. -/
structure Ordered (P Q : Finset I) : Prop where
  max : a.bounded 12
  localRows : a.localTwelve
  left : a.row a.J P
  right : a.row a.J Q
  lc : P.card = 12
  rc : Q.card = 12
  apart : Disjoint P Q
  cost : a.x a.J Q ≤ a.x a.J P

theorem uniform (h : a.Ordered P Q) : 2 ≤ a.x a.J Q + a.u a.J P := by
  have ht := a.demand h.right h.left.sub.1 h.apart.symm
  rw [h.lc] at ht
  push_cast at ht
  have hs : (12:ℝ) ≤ 6 * a.x a.J Q + 6 * a.u a.J P := by
    refine ht.trans ?_
    rw [a.pool h.right,u,amt,amt,a.times,a.times,a.plus]
    refine a.less fun R hr => ?_
    by_cases he : R = P
    · subst R
      norm_num [h.apart.symm,h.lc]
    have h₆ : (P ∩ R).card ≤ 6 := by
      by_contra! hv
      have hu := a.cut h.left h.lc hr he (by omega)
      have := ((h.localRows P h.left h.lc).1 _ hu (by omega)).resolve_right
        (a.small_side h.max h.left h.right h.lc h.apart h.cost hu)
      omega
    have h₇ : ((P ∩ R).card:ℝ) ≤ 6 := by exact_mod_cast h₆
    by_cases hd : Disjoint Q R <;> simp [hd,he,h₇]
  linarith only [hs]

theorem trapped (h : a.Ordered P Q) : a.confined P Q := by
  intro R hr hd he
  by_contra hn
  have hu := a.cut h.left h.lc hr (fun t => hn (by rw [t])) (by omega)
  have hb := (((h.localRows _ h.left h.lc).1 _ hu (by omega)).resolve_right (by omega)).2
  have hx := a.six_heavy (by linarith only [a.small h.left]) hu hb disjoint_sdiff_self_left he
  have hz := a.three (P:=P \ (P ∩ R)) (by rw [card_sdiff_of_subset hu.sub.1,h.lc,he];decide)
  obtain ⟨k,hk,hkP,hkQ,hkR⟩ := a.exterior (X:=R) (P:=P) (Q:=Q)
    (by rw [h.lc,h.rc,he];have := h.max _ hr;omega)
  have hmass : 1 + a.u a.J P + a.u P (P ∩ R) ≤ a.x a.J Q := by
    rw [a.trace_u h.left.sub.1 hu]
    refine a.two_classes h.right hk hkQ (F:=fun S => S = P)
      (fun _ _ hs => by rw [hs];exact ⟨h.apart.symm,hkP⟩) ?_ ?_
    · intro S hs hs'
      obtain ⟨hd',ht⟩ := a.side_in h.left hu (by omega) h.apart hr rfl hn hd hs hs'
      exact ⟨hd',fun t => hkR ((mem_union.mp (ht t)).resolve_left hkP)⟩
    intro S _ hs hs'
    rw [hs,inter_self] at hs'
    exact hu.sub.2 hs'.le
  linarith only [hx,hz,hmass,a.uniform h,h.cost,a.split h.left.sub.1,a.cap]

theorem tiny (h : a.Ordered P Q) {R : Finset I} (hr : a.row a.J R) (hd : Disjoint Q R)
    (hne : R ≠ P) : (P ∩ R).card ≤ 4 ∨ R ⊆ P ∧ R.card = 6 := by
  by_cases he : (P ∩ R).card ≤ 4
  · exact Or.inl he
  have hu := a.cut h.left h.lc hr hne (by omega)
  have h₆ := (((h.localRows _ h.left h.lc).1 _ hu (by omega)).resolve_right
    (a.small_side h.max h.left h.right h.lc h.apart h.cost hu)).1
  have hs := a.trapped h R hr hd h₆
  exact Or.inr ⟨hs,by rwa [inter_eq_right.mpr hs] at h₆⟩

/-! ## A second twelve-row forced in the cheaper pool -/

theorem ordered_mass (h : a.Ordered P Q) :
    a.x a.J Q < 13/7 ∧ 7/3 ≤ a.u a.J P + a.x a.J Q ∧
    a.u a.J P + a.x a.J Q < a.β a.J - 1 ∧ a.β a.J < 24/7 := by
  obtain ⟨hp,hw,_⟩ := h.localRows _ h.left h.lc
  have hh := a.corrected h.left h.lc h.right h.apart hp (a.trapped h)
  rw [a.eight_zero (fun _ => a.small_side h.max h.left h.right h.lc h.apart h.cost)] at hh
  have hs := a.short_zero h.max h.left
  have hv := a.internal_bound h.left h.right h.apart h.lc
  have ht := a.beta_big h.left (by rw [h.lc];decide)
  have hn : 0 ≤ a.internalSix P := a.nn _ _
  have hu : a.u a.J P + a.x a.J Q < a.β a.J - 1 := by
    linarith only [hw,ht,a.split h.left.sub.1,a.cap,h.cost]
  exact ⟨by linarith only [hh,hs,hu,hn],by linarith only [hv,hh],hu,
    by linarith only [hs,hn]⟩

theorem another (h : a.Ordered P Q) :
    ∃ R, a.row a.J R ∧ Disjoint Q R ∧ R.card = 12 ∧ R ≠ P := by
  by_contra! hn
  have ht := a.all_demand h.right
  rw [a.size,h.rc] at ht
  push_cast at ht
  have hd : (33:ℝ) - 12 ≤ 11 * a.x a.J Q + a.u a.J P := by
    refine ht.trans ?_
    rw [a.pool h.right,u,amt,amt,a.times,a.plus]
    refine a.less fun R hr => ?_
    by_cases hd : Disjoint Q R
    · by_cases he : R = P
      · subst R;norm_num [h.apart.symm,h.lc]
      have h₁ : (R.card:ℝ) ≤ 11 := by
        exact_mod_cast (show R.card ≤ 11 by
          have := h.max _ hr
          have hne : R.card ≠ 12 := fun ht => he (hn R hr hd ht)
          omega)
      simp [hd,he,h₁]
    simpa only [no hd,zero_mul,mul_zero,zero_add] using mark_nn (R = P)
  obtain ⟨h₁,_,h₂,h₃⟩ := a.ordered_mass h
  linarith only [hd,h₁,h₂,h₃]

theorem joined (h : a.Ordered P Q) (r : a.Ordered R Q) (hne : R ≠ P) :
    a.J ⊆ (P ∪ R) ∪ Q := by
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  simp only [mem_union,not_or] at hi'
  have hh := a.two_classes h.right hi hi'.2 (F:=fun S => S = P) (G:=fun S => S = R)
    (fun S _ hs => by rw [hs];exact ⟨h.apart.symm,hi'.1.1⟩)
    (fun S _ hs => by rw [hs];exact ⟨r.apart.symm,hi'.1.2⟩)
    (fun _ _ hs hs' => hne (hs'.symm.trans hs))
  change 1 + a.u a.J P + a.u a.J R ≤ a.x a.J Q at hh
  obtain ⟨h₁,h₂,_⟩ := a.ordered_mass h
  have h₃ := (a.ordered_mass r).2.1
  linarith only [hh,h₁,h₂,h₃]

/-! ## Two distinct twelve-rows cannot be disjoint -/

theorem no_join (h : a.Ordered P Q) (r : a.Ordered R Q) (hne : R ≠ P) : False := by
  have hh := a.joined h r hne
  have cap (S) (hs : a.row a.J S) (hd : Disjoint Q S)
      (hp : S ≠ P) (hr : S ≠ R) : S.card ≤ 8 := by
    rcases a.tiny h hs hd hp with h₁|h₁
    · rcases a.tiny r hs hd hr with h₂|h₂
      · have ht : S ⊆ (P ∩ S) ∪ (R ∩ S) := by
          intro i hi
          rcases mem_union.mp ((mem_union.mp (hh (hs.sub.1 hi))).resolve_right
            (fun t => disjoint_left.mp hd t hi)) with t|t
          · exact mem_union_left _ (mem_inter.mpr ⟨t,hi⟩)
          exact mem_union_right _ (mem_inter.mpr ⟨t,hi⟩)
        have := (card_le_card ht).trans (card_union_le _ _)
        omega
      omega
    omega
  have hx := a.all_demand h.right
  rw [a.size,h.rc] at hx
  push_cast at hx
  have hu : (33:ℝ) - 12 ≤
      8 * a.x a.J Q + 4 * a.u a.J P + 4 * a.u a.J R := by
    refine hx.trans ?_
    rw [a.pool h.right,u,u,amt,amt,amt,a.times,a.times,a.times,a.plus,a.plus]
    refine a.less fun S hs => ?_
    by_cases ht : S = P
    · subst S;norm_num [h.apart.symm,h.lc,Ne.symm hne]
    by_cases ht' : S = R
    · subst S;norm_num [r.apart.symm,r.lc,hne]
    by_cases hd : Disjoint Q S
    · have h₈ : (S.card:ℝ) ≤ 8 := by exact_mod_cast cap S hs hd ht ht'
      simp [hd,ht,ht',h₈]
    simp [hd,ht,ht']
  obtain ⟨_,_,h₁,h₂⟩ := a.ordered_mass h
  have h₃ := (a.ordered_mass r).2.2.1
  linarith only [h₁,h₂,h₃,hu]

theorem intersect (hm : a.bounded 12) (hl : a.localTwelve) : a.intersecting 12 := by
  intro A B ha hb hA hB hd
  let E := a.J.powerset.filter fun S => a.row a.J S ∧ S.card = 12 ∧
    ∃ R, a.row a.J R ∧ R.card = 12 ∧ Disjoint R S
  have hmem (S) (hs : a.row a.J S) (hs' : S.card = 12)
      (R) (hr : a.row a.J R) (hr' : R.card = 12) (hd : Disjoint R S) : S ∈ E :=
    mem_filter.mpr ⟨mem_powerset.mpr hs.sub.1,hs,hs',R,hr,hr',hd⟩
  obtain ⟨Q,hq,hmin⟩ := exists_min_image E (a.x a.J)
    (show E.Nonempty from ⟨B,hmem B hb hB A ha hA hd⟩)
  obtain ⟨hq,hq',P,hp,hp',hd⟩ := (mem_filter.mp hq).2
  have h (S) (hs : a.row a.J S) (he : S.card = 12) (ht : Disjoint S Q) :
      a.Ordered S Q :=
    ⟨hm,hl,hs,hq,he,hq',ht,hmin S (hmem S hs he Q hq hq' ht.symm)⟩
  have p := h P hp hp' hd
  obtain ⟨R,hr,hd',hr',hn⟩ := a.another p
  exact a.no_join p (h R hr hr' hd'.symm) hn

theorem below_twelve (hm : a.bounded 12) (hl : a.localTwelve) : a.bounded 11 := by
  intro P hp
  by_contra! h
  have he := le_antisymm (hm _ hp) h
  have hi := a.intersect hm hl
  obtain ⟨hu,_,hw⟩ := hl P hp he
  exact a.finish_twelve hm hi hp he hu (hw (a.twelve_price hm hi hp he).2)

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
