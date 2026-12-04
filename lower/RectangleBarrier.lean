import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Phase3.RectangleBarrier

abbrev Index (h : ℕ) := Fin h × Fin h
abbrev Variable (h : ℕ) := Option (Fin h × Bool)
abbrev Assignment (h : ℕ) := Variable h → Bool
abbrev Clause (h : ℕ) := Finset (Variable h × Bool)
abbrev CNF (h m : ℕ) := Fin m → Clause h

def clauseHolds {h : ℕ} (c : Clause h) (v : Assignment h) : Prop :=
  ∃ l ∈ c, v l.1 = l.2

def models {h m : ℕ} (F : CNF h m) (v : Assignment h) : Prop :=
  ∀ a, clauseHolds (F a) v

/-- The clauses are ¬x ∨ yᵢ ∨ zⱼ for all pairs of leaves. -/
def rectangle {h : ℕ} (v : Assignment h) : Prop :=
  ∀ i j : Fin h, v none = false ∨ v (some (i,false)) = true ∨ v (some (j,true)) = true

def bad {h : ℕ} (p : Index h) : Assignment h
  | none => true
  | some (i,false) => decide (i ≠ p.1)
  | some (j,true) => decide (j ≠ p.2)

def centre {h : ℕ} (p : Index h) : Assignment h := Function.update (bad p) none false
def left {h : ℕ} (p : Index h) : Assignment h :=
  Function.update (bad p) (some (p.1,false)) true
def right {h : ℕ} (p : Index h) : Assignment h :=
  Function.update (bad p) (some (p.2,true)) true

theorem witnesses_legal {h : ℕ} (p : Index h) :
    rectangle (centre p) ∧ rectangle (left p) ∧ rectangle (right p) := by
  refine ⟨fun i j => Or.inl (by simp [centre]), ?_, ?_⟩
  · intro i j
    apply Or.inr <| Or.inl ?_
    by_cases hi : i = p.1 <;> simp [left, Function.update, bad, hi]
  · intro i j
    apply Or.inr <| Or.inr ?_
    by_cases hj : j = p.2 <;> simp [right, Function.update, bad, hj]

private theorem literal_of_update {h : ℕ} {c : Clause h} {v : Assignment h}
    {x : Variable h} {b : Bool} (hfail : ¬ clauseHolds c v)
    (hgood : clauseHolds c (Function.update v x b)) : (x,b) ∈ c := by
  obtain ⟨⟨y,a⟩, hm, hv⟩ := hgood
  change Function.update v x b y = a at hv
  by_cases he : y = x
  · subst y
    simp at hv
    simpa only [← hv] using hm
  · exact (hfail ⟨(y,a), hm, by simpa [Function.update_of_ne he] using hv⟩).elim

def centreClauses {h m : ℕ} (F : CNF h m) : Finset (Fin m) :=
  Finset.univ.filter fun a => (none, false) ∈ F a

/-- Each triple of accepted neighbours forces a different clause
    containing the negative centre. The output width is unrestricted. -/
theorem triple_count {h m : ℕ} (F : CNF h m) (T : Finset (Index h))
    (hsound : ∀ v, models F v → rectangle v)
    (hT : ∀ p ∈ T, models F (centre p) ∧ models F (left p) ∧ models F (right p)) :
    T.card ≤ (centreClauses F).card := by
  classical
  have fails (p : Index h) : ∃ a, ¬ clauseHolds (F a) (bad p) := by
    apply Classical.not_forall.mp
    intro hm
    have hp := hsound _ hm p.1 p.2
    simp [bad] at hp
  choose a ha using fails
  have key (p : ↥T) :
      (none, false) ∈ F (a p.val) ∧
      (some (p.val.1,false), true) ∈ F (a p.val) ∧
      (some (p.val.2,true), true) ∈ F (a p.val) := by
    obtain ⟨hc,hl,hr⟩ := hT p.val p.property
    exact ⟨literal_of_update (ha p.val) (hc _), literal_of_update (ha p.val) (hl _),
      literal_of_update (ha p.val) (hr _)⟩
  let witness (p : ↥T) : ↥(centreClauses F) :=
    ⟨a p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key p).1⟩⟩
  have inj : Function.Injective witness := by
    intro p q he
    have he' : a p.val = a q.val := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · by_contra hi
      have hm : (some (p.val.1,false), true) ∈ F (a q.val) := he' ▸ (key p).2.1
      exact ha q.val ⟨_, hm, by simpa [bad] using hi⟩
    · by_contra hj
      have hm : (some (p.val.2,true), true) ∈ F (a q.val) := he' ▸ (key p).2.2
      exact ha q.val ⟨_, hm, by simpa [bad] using hj⟩
  simpa using Fintype.card_le_of_injective witness inj

noncomputable def accepted {h m : ℕ} (F : CNF h m) (v : Index h → Assignment h) :
    Finset (Index h) := by
  classical
  exact Finset.univ.filter fun p => models F (v p)

/-- With h² ≥ 2D, at most five sixths of the 3h² witness labels survive. -/
theorem sixth_missing {h m D : ℕ} (F : CNF h m) (hsound : ∀ v, models F v → rectangle v)
    (hD : (centreClauses F).card ≤ D) (hh : 2 * D ≤ h*h) :
    2 * ((accepted F centre).card + (accepted F left).card + (accepted F right).card)
      ≤ 5 * (h*h) := by
  classical
  let A := accepted F centre
  let B := accepted F left
  let C := accepted F right
  have hT := triple_count F ((A ∩ B) ∩ C) hsound (by
    intro p hp
    obtain ⟨hab,hc⟩ := Finset.mem_inter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hab
    exact ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
      (Finset.mem_filter.mp hc).2⟩)
  have bnd (S : Finset (Index h)) : S.card ≤ h*h := by
    simpa [Index] using Finset.card_le_univ S
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∩ B) C
  have h₃ := bnd (A ∪ B)
  have h₄ := bnd ((A ∩ B) ∪ C)
  change 2 * (A.card + B.card + C.card) ≤ 5 * (h*h)
  omega

end Phase3.RectangleBarrier
