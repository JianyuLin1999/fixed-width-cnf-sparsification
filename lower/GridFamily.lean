import RectangleBarrier
import BlockOptions

namespace Phase3.GridFamily

open BlockOptions

abbrev Label (h : ℕ) := Sum (RectangleBarrier.Index h) (Sum (RectangleBarrier.Index h) (RectangleBarrier.Index h))
abbrev Variable (t h : ℕ) := Fin t × RectangleBarrier.Variable h
abbrev Assignment (t h : ℕ) := Variable t h → Bool
abbrev Clause (t h : ℕ) := Finset (Variable t h × Bool)
abbrev CNF (t h m : ℕ) := Fin m → Clause t h

def decode {h : ℕ} : Label h → RectangleBarrier.Assignment h
  | .inl p => RectangleBarrier.centre p
  | .inr (.inl p) => RectangleBarrier.left p
  | .inr (.inr p) => RectangleBarrier.right p

def decodeWord {t h : ℕ} (w : Word t (Label h)) : Assignment t h :=
  fun p => decode (w p.1) p.2

def grid {t h : ℕ} (v : Assignment t h) : Prop :=
  ∀ i, RectangleBarrier.rectangle (fun x => v (i,x))

theorem decodeWord_legal {t h : ℕ} (w : Word t (Label h)) : grid (decodeWord w) := by
  intro i
  change RectangleBarrier.rectangle (decode (w i))
  rcases w i with p | p | p
  · exact (RectangleBarrier.witnesses_legal p).1
  · exact (RectangleBarrier.witnesses_legal p).2.1
  · exact (RectangleBarrier.witnesses_legal p).2.2

def clauseHolds {t h : ℕ} (c : Clause t h) (v : Assignment t h) : Prop :=
  ∃ l ∈ c, v l.1 = l.2

def models {t h m : ℕ} (F : CNF t h m) (v : Assignment t h) : Prop :=
  ∀ q, clauseHolds (F q) v

def sourceClause {t h : ℕ} (i : Fin t) (p : RectangleBarrier.Index h) : Clause t h :=
  {((i,none),false), ((i,some (p.1,false)),true), ((i,some (p.2,true)),true)}

theorem source_width {t h : ℕ} (i : Fin t) (p : RectangleBarrier.Index h) :
    (sourceClause i p).card = 3 := by
  simp [sourceClause]

theorem source_semantics {t h : ℕ} (v : Assignment t h) :
    (∀ i p, clauseHolds (sourceClause i p) v) ↔ grid v := by
  have eval (i : Fin t) (p : RectangleBarrier.Index h) :
      clauseHolds (sourceClause i p) v ↔
        v (i,none) = false ∨ v (i,some (p.1,false)) = true ∨ v (i,some (p.2,true)) = true := by
    simp [clauseHolds, sourceClause]
  exact ⟨fun hs i a b => (eval i (a,b)).mp (hs i (a,b)),
    fun hs i p => (eval i p).mpr (hs i p.1 p.2)⟩

theorem variable_card (t h : ℕ) : Fintype.card (Variable t h) = t * (2*h + 1) := by
  simp [Variable, RectangleBarrier.Variable, Nat.mul_comm]

private def inputIndex (t h : ℕ) : Fin t × RectangleBarrier.Index h ≃ Fin (t * (h*h)) :=
  ((Equiv.refl (Fin t)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- All h² three-literal clauses of each of the t disjoint grid blocks. -/
def input (t h : ℕ) : CNF t h (t * (h*h)) := fun q =>
  let p := (inputIndex t h).symm q
  sourceClause p.1 p.2

theorem input_width (t h : ℕ) (q : Fin (t * (h*h))) : ((input t h) q).card = 3 :=
  source_width _ _

theorem models_input {t h : ℕ} (v : Assignment t h) : models (input t h) v ↔ grid v := by
  rw [← source_semantics]
  constructor
  · intro hs i p
    have hq := hs (inputIndex t h (i,p))
    simpa [input] using hq
  · exact fun hs q => hs _ _

def centreClauses {t h m : ℕ} (F : CNF t h m) (i : Fin t) : Finset (Fin m) :=
  Finset.univ.filter fun q => ((i,none),false) ∈ F q

noncomputable def words {t h m : ℕ} (F : CNF t h m) : Finset (Word t (Label h)) := by
  classical
  exact Finset.univ.filter fun w => models F (decodeWord w)

@[simp] theorem mem_words {t h m : ℕ} {F : CNF t h m} {w : Word t (Label h)} :
    w ∈ words F ↔ models F (decodeWord w) := by classical simp [words]

theorem label_card (h : ℕ) : Fintype.card (Label h) = 3 * (h*h) := by
  simp [Label, RectangleBarrier.Index]; omega

private def splice {t h : ℕ} (u : Assignment t h) (i : Fin t) (x : RectangleBarrier.Assignment h) :
    Assignment t h := fun p => if p.1 = i then x p.2 else u p

private def leafIndex {h : ℕ} : Label h → Fin h
  | .inl p | .inr (.inl p) | .inr (.inr p) => p.1

/-- A clause already satisfied off the chosen block becomes a tautology
    on a leaf. Its replacement uses no occurrence of the negative centre. -/
private noncomputable def freezeClause {t h : ℕ} (c : Clause t h) (u : Assignment t h)
    (i : Fin t) (j : Fin h) : RectangleBarrier.Clause h := by
  classical
  exact if ∃ l ∈ c, l.1.1 ≠ i ∧ u l.1 = l.2 then
      {(some (j,false),true), (some (j,false),false)}
    else (c.filter (fun l => l.1.1 = i)).image (fun l => (l.1.2,l.2))

private theorem freeze_iff {t h : ℕ} (c : Clause t h) (u : Assignment t h) (i : Fin t)
    (j : Fin h) (x : RectangleBarrier.Assignment h) :
    RectangleBarrier.clauseHolds (freezeClause c u i j) x ↔ clauseHolds c (splice u i x) := by
  classical
  unfold freezeClause
  split
  next hy =>
    obtain ⟨l,hl,hi,he⟩ := hy
    constructor
    · exact fun _ => ⟨l,hl, by simpa [splice, hi] using he⟩
    · intro _
      exact ⟨(some (j,false),x (some (j,false))),
        by cases x (some (j,false)) <;> simp, rfl⟩
  next hn =>
    constructor
    · rintro ⟨l,hl,he⟩
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hc,hi⟩ := Finset.mem_filter.mp hb
      exact ⟨b,hc, by simpa [splice, hi] using he⟩
    · rintro ⟨l,hl,he⟩
      by_cases hi : l.1.1 = i
      · exact ⟨(l.1.2,l.2), Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hi⟩,rfl⟩,
          by simpa [splice,hi] using he⟩
      · exact (hn ⟨l,hl,hi,by simpa [splice,hi] using he⟩).elim

private theorem freeze_centre {t h : ℕ} (c : Clause t h) (u : Assignment t h)
    (i : Fin t) (j : Fin h) :
    (none,false) ∈ freezeClause c u i j → ((i,none),false) ∈ c := by
  classical
  unfold freezeClause
  split
  · simp
  · intro hm
    obtain ⟨⟨⟨a,v⟩,b⟩,hp,he⟩ := Finset.mem_image.mp hm
    obtain ⟨hc,ha⟩ := Finset.mem_filter.mp hp
    cases he
    change a = i at ha
    simpa only [ha] using hc

private theorem splice_word {t h : ℕ} (w : Word t (Label h)) (i : Fin t) (a : Label h) :
    splice (decodeWord w) i (decode a) = decodeWord (Function.update w i a) := by
  funext p
  obtain ⟨j,v⟩ := p
  by_cases hj : j = i <;> simp [splice, decodeWord, Function.update, hj]

private theorem denied_count {t h m D : ℕ} (F : CNF t h m)
    (hsound : ∀ v, models F v → grid v) (hc : ∀ i, (centreClauses F i).card ≤ D)
    (hh : 2*D ≤ h*h) (w : Word t (Label h)) (i : Fin t) :
    (Fintype.card (Label h) : ℝ) ≤ 6 * ((denied (words F) w i).card : ℝ) := by
  classical
  let Rf : RectangleBarrier.CNF h m := fun q => freezeClause (F q) (decodeWord w) i (leafIndex (w i))
  have lift (x : RectangleBarrier.Assignment h) : RectangleBarrier.models Rf x ↔ models F (splice (decodeWord w) i x) := by
    exact forall_congr' (fun q => freeze_iff (F q) _ _ _ x)
  have hsafe (x) (hx : RectangleBarrier.models Rf x) : RectangleBarrier.rectangle x := by
    simpa [splice] using hsound _ ((lift x).mp hx) i
  have hc0 : (RectangleBarrier.centreClauses Rf).card ≤ D := by
    refine (Finset.card_le_card ?_).trans (hc i)
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      freeze_centre (F q) _ _ _ (Finset.mem_filter.mp hq).2⟩
  have hsix := RectangleBarrier.sixth_missing Rf hsafe hc0 hh
  let good := Finset.univ.filter fun a : Label h => RectangleBarrier.models Rf (decode a)
  have hgood : good = (RectangleBarrier.accepted Rf RectangleBarrier.centre).disjSum
      ((RectangleBarrier.accepted Rf RectangleBarrier.left).disjSum (RectangleBarrier.accepted Rf RectangleBarrier.right)) := by
    ext a
    dsimp only [good]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rcases a with p | p | p <;> simp [RectangleBarrier.accepted, decode]
  have hd : denied (words F) w i = goodᶜ := by
    ext a
    simp [denied, good, lift, splice_word]
  have hgn : good.card = (RectangleBarrier.accepted Rf RectangleBarrier.centre).card +
      (RectangleBarrier.accepted Rf RectangleBarrier.left).card + (RectangleBarrier.accepted Rf RectangleBarrier.right).card := by
    rw [hgood, Finset.card_disjSum, Finset.card_disjSum, Nat.add_assoc]
  have hbound := Finset.card_le_univ good
  have hn : Fintype.card (Label h) ≤ 6 * (denied (words F) w i).card := by
    rw [hd, Finset.card_compl]
    rw [label_card] at hbound ⊢
    omega
  exact_mod_cast hn

private theorem denied_clause {t h m k : ℕ} (F : CNF t h m)
    (hk : ∀ q, (F q).card ≤ k) (w : Word t (Label h)) (hw : w ∈ words F) (i : Fin t)
    (a : Label h) (ha : a ∈ denied (words F) w i) :
    ∃ T, T.card ≤ k ∧ BlocksExtension (words F) w i a T := by
  classical
  have hbad : ¬ models F (decodeWord (Function.update w i a)) := by
    simpa [denied] using ha
  obtain ⟨q,hq⟩ := Classical.not_forall.mp hbad
  let T := (F q).image (fun l => l.1.1)
  refine ⟨T, Finset.card_image_le.trans (hk q), ?_, ?_⟩
  · obtain ⟨l,hl,he⟩ := (mem_words.mp hw) q
    by_contra hn
    have hi : l.1.1 ≠ i := fun hh => hn (Finset.mem_image.mpr ⟨l,hl,hh⟩)
    exact hq ⟨l,hl,by simpa [decodeWord, Function.update_of_ne hi] using he⟩
  · intro v hv hvi hrest
    obtain ⟨l,hl,he⟩ := (mem_words.mp hv) q
    have ht : l.1.1 ∈ T := Finset.mem_image.mpr ⟨l,hl,rfl⟩
    have heq : Function.update w i a l.1.1 = v l.1.1 := by
      by_cases hi : l.1.1 = i
      · simp [hi,hvi]
      · simp [Function.update_of_ne hi, hrest _ ht hi]
    exact hq ⟨l,hl, by simpa only [decodeWord,heq] using he⟩

theorem output_conditions {t h m D k : ℕ} (F : CNF t h m)
    (hsound : ∀ v, models F v → grid v) (hc : ∀ i, (centreClauses F i).card ≤ D)
    (hk : ∀ q, (F q).card ≤ k) (hh : 2*D ≤ h*h) :
    ∀ w ∈ words F, ∀ i, (Fintype.card (Label h) : ℝ) ≤
      6 * ((denied (words F) w i).card : ℝ) ∧
      ∀ a ∈ denied (words F) w i, ∃ T, T.card ≤ k ∧ BlocksExtension (words F) w i a T := by
  intro w hw i
  exact ⟨denied_count F hsound hc hh w i, denied_clause F hk w hw i⟩

end Phase3.GridFamily
