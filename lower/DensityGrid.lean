import StandardModel

/-! Complete multipartite CNFs and the local obstruction for clause density. -/
namespace Phase3.DensityGrid

open StandardModel BlockOptions

abbrev Variable (t k h : ℕ) := Fin t × (Fin k × Fin h)
abbrev Cell (k h : ℕ) := Fin k → Fin h
abbrev Label (k h : ℕ) := Cell k h × Fin k

/-- One positive literal in each of the k rows, within a single block. -/
def source {t k h : ℕ} (i : Fin t) (p : Cell k h) : Clause (Variable t k h) :=
  Finset.univ.map ⟨fun j => ((i,j,p j),true),
    fun _ _ e => congrArg (fun l : Variable t k h × Bool => l.1.2.1) e⟩

@[simp] theorem mem_source {t k h : ℕ} {i : Fin t} {p : Cell k h}
    {b : Fin t} {j : Fin k} {s : Fin h} {v : Bool} :
    ((b,j,s),v) ∈ source i p ↔ b = i ∧ s = p j ∧ v = true := by
  constructor
  · intro hm
    obtain ⟨r,_,e⟩ := Finset.mem_map.mp hm
    change ((i,r,p r),true) = ((b,j,s),v) at e
    cases e
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

@[simp] theorem source_card {t k h : ℕ} (i : Fin t) (p : Cell k h) :
    (source i p).card = k := by simp [source]

def input (t k h : ℕ) : Formula (Variable t k h) :=
  Finset.univ.image fun z : Fin t × Cell k h => source z.1 z.2

theorem source_mem {t k h : ℕ} (i : Fin t) (p : Cell k h) : source i p ∈ input t k h :=
  Finset.mem_image.mpr ⟨(i,p),Finset.mem_univ _,rfl⟩

theorem source_injective {t k h : ℕ} (hk : 0 < k) :
    Function.Injective (fun z : Fin t × Cell k h => source z.1 z.2) := by
  rintro ⟨i,p⟩ ⟨i',p'⟩ eq
  change source i p = source i' p' at eq
  have atRow (j : Fin k) : i = i' ∧ p j = p' j := by
    have hm : ((i,j,p j),true) ∈ source i p := by simp
    rw [eq] at hm
    simpa using hm
  exact Prod.ext (atRow ⟨0,hk⟩).1 (funext fun j => (atRow j).2)

theorem input_proper (t k h : ℕ) : Proper (input t k h) := by
  rintro c hc ⟨i,j,s⟩ _ hn
  obtain ⟨⟨b,p⟩,_,rfl⟩ := Finset.mem_image.mp hc
  simp at hn

theorem input_usesAll (t k h : ℕ) : UsesAll (input t k h) := by
  rintro ⟨i,j,s⟩
  refine ⟨source i (fun _ => s),source_mem _ _,true,?_⟩
  simp

theorem input_width (t k h : ℕ) (c : Clause (Variable t k h)) (hc : c ∈ input t k h) :
    c.card ≤ k := by
  obtain ⟨⟨i,p⟩,_,rfl⟩ := Finset.mem_image.mp hc
  exact (source_card i p).le

/-- Each label repairs its indicated row, leaving one false variable per other row. -/
def decodeWord {t k h : ℕ} (w : Word t (Label k h)) (v : Variable t k h) : Bool :=
  decide (v.2.1 = (w v.1).2 ∨ v.2.2 ≠ (w v.1).1 v.2.1)

theorem decode_legal {t k h : ℕ} (w : Word t (Label k h)) :
    models (input t k h) (decodeWord w) := by
  intro c hc
  obtain ⟨⟨i,p⟩,_,rfl⟩ := Finset.mem_image.mp hc
  refine ⟨((i,(w i).2,p (w i).2),true),by simp,?_⟩
  simp [decodeWord]

noncomputable def words {t k h : ℕ} (G : Formula (Variable t k h)) :
    Finset (Word t (Label k h)) := by
  classical
  exact Finset.univ.filter fun w => models G (decodeWord w)

@[simp] theorem mem_words {t k h : ℕ} {G : Formula (Variable t k h)} {w : Word t (Label k h)} :
    w ∈ words G ↔ models G (decodeWord w) := by classical simp [words]

private def bad {t k h : ℕ} (w : Word t (Label k h)) (i : Fin t) (p : Cell k h)
    (v : Variable t k h) : Bool :=
  if v.1 = i then decide (v.2.2 ≠ p v.2.1) else decodeWord w v

private theorem bad_illegal {t k h : ℕ} (w : Word t (Label k h)) (i : Fin t) (p : Cell k h) :
    ¬ models (input t k h) (bad w i p) := by
  intro legal
  obtain ⟨⟨⟨b,j,s⟩,v⟩,hl,ev⟩ := legal _ (source_mem i p)
  obtain ⟨rfl,rfl,rfl⟩ := mem_source.mp hl
  simp [bad] at ev

private theorem repair_off {t k h : ℕ} (w : Word t (Label k h)) (i : Fin t) (p : Cell k h)
    (j : Fin k) (v : Variable t k h) (hne : v ≠ (i,j,p j)) :
    decodeWord (Function.update w i (p,j)) v = bad w i p v := by
  rcases v with ⟨b,r,s⟩
  by_cases hb : b = i
  · subst b
    by_cases hr : r = j
    · subst r
      have hs : s ≠ p j := by rintro rfl; exact hne rfl
      simp [bad,decodeWord,hs]
    · simp [bad,decodeWord,hr]
  · simp [bad,decodeWord,hb]

/-- A width-k clause which fails at the bad cell and accepts all its one-bit
repairs has all its slots occupied by the cell's k distinct positive literals. -/
theorem forced_clause {t k h : ℕ} (w : Word t (Label k h)) (i : Fin t) (p : Cell k h)
    (c : Clause (Variable t k h)) (width : c.card ≤ k) (fails : ¬ clauseModels c (bad w i p))
    (repairs : ∀ j : Fin k, clauseModels c (decodeWord (Function.update w i (p,j)))) :
    source i p = c := by
  apply Finset.eq_of_subset_of_card_le _ (by simpa using width)
  intro l hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨⟨v,b⟩,hmem,hval⟩ := repairs j
  by_cases heq : v = (i,j,p j)
  · subst v
    have htrue : b = true := by simpa [decodeWord] using hval.symm
    subst b
    exact hmem
  · exact (fails ⟨(v,b),hmem, (repair_off w i p j v heq).symm.trans hval⟩).elim

/-- Every cell whose grid clause is absent from an output loses a label. -/
theorem missing_flip {t k h : ℕ} (G : Formula (Variable t k h))
    (sound : ∀ v, models G v → models (input t k h) v) (width : ∀ c ∈ G, c.card ≤ k)
    (w : Word t (Label k h)) (i : Fin t) (p : Cell k h) (hm : source i p ∉ G) :
    ∃ j : Fin k, (p,j) ∈ denied (words G) w i := by
  classical
  by_contra! none
  have rejects : ¬ models G (bad w i p) := fun hg => bad_illegal w i p (sound _ hg)
  unfold models at rejects
  push Not at rejects
  obtain ⟨c,hc,hfalse⟩ := rejects
  apply hm
  rw [forced_clause w i p c (width _ hc) hfalse]
  · exact hc
  · intro j
    have good : Function.update w i (p,j) ∈ words G := by simpa [denied] using none j
    exact (mem_words.mp good) c hc

/-- A denied letter has a certificate on at most k blocks, even when the
output contains clauses joining different blocks. -/
theorem certificate {t k h : ℕ} (G : Formula (Variable t k h)) (width : ∀ c ∈ G, c.card ≤ k)
    (w : Word t (Label k h)) (hw : w ∈ words G) (i : Fin t) (a : Label k h)
    (ha : a ∈ denied (words G) w i) :
    ∃ T : Finset (Fin t), T.card ≤ k ∧ BlocksExtension (words G) w i a T := by
  classical
  have badModel : ¬ models G (decodeWord (Function.update w i a)) := by simpa [denied] using ha
  unfold models at badModel
  push Not at badModel
  obtain ⟨c,hc,hfalse⟩ := badModel
  let T := c.image (fun l => l.1.1)
  refine ⟨T, Finset.card_image_le.trans (width c hc), ?_, ?_⟩
  · obtain ⟨l,hl,he⟩ := (mem_words.mp hw) c hc
    by_contra hn
    have hi : l.1.1 ≠ i := fun hh => hn (Finset.mem_image.mpr ⟨l,hl,hh⟩)
    exact hfalse ⟨l,hl,by simpa [decodeWord, Function.update_of_ne hi] using he⟩
  · intro v hv hvi hrest
    obtain ⟨l,hl,he⟩ := (mem_words.mp hv) c hc
    have ht : l.1.1 ∈ T := Finset.mem_image.mpr ⟨l,hl,rfl⟩
    have heq : Function.update w i a l.1.1 = v l.1.1 := by
      by_cases hi : l.1.1 = i
      · simp [hi,hvi]
      · simp [Function.update_of_ne hi, hrest _ ht hi]
    exact hfalse ⟨l,hl, by simpa only [decodeWord,heq] using he⟩

end Phase3.DensityGrid
