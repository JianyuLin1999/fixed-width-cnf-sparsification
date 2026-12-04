import GridSparsification

/-! A variable-numbered, extensional model for sparsification. A formula is a
finite set of clauses. Each signed literal is charged once per containing clause.
The output bound may include a polynomial in the number of input variables. -/
namespace Phase3.StandardModel
open Filter

abbrev Clause (V : Type*) := Finset (V × Bool)
abbrev Formula (V : Type*) := Finset (Clause V)

def clauseModels {V : Type*} (c : Clause V) (v : V → Bool) : Prop :=
  ∃ l ∈ c, v l.1 = l.2

def models {V : Type*} (F : Formula V) (v : V → Bool) : Prop :=
  ∀ c ∈ F, clauseModels c v

def literalCount {V : Type*} [DecidableEq V] (F : Formula V) (l : V × Bool) : ℕ :=
  (F.filter (fun c => l ∈ c)).card

/-- Outputs on the same numbered variables form an exact union of the input models. -/
def Cover {n : ℕ} (F : Formula (Fin n)) (D M : ℕ) : Prop :=
  ∃ G : Fin M → Formula (Fin n),
    (∀ v, models F v ↔ ∃ o, models (G o) v) ∧
    (∀ o, ∀ c ∈ G o, c.card ≤ 3) ∧ (∀ o l, literalCount (G o) l ≤ D)

/-- For fixed D and ε, the polynomial and the threshold in n are uniform over inputs. -/
def SparsifiesAt (D : ℕ) (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), (∀ c ∈ F, c.card ≤ 3) →
      ∃ M : ℕ, Cover F D M ∧ (M:ℝ) ≤ C*(1+(n:ℝ))^p*(2:ℝ)^(ε*n)

private def move {V W : Type*} (e : V ≃ W) (c : Clause V) : Clause W :=
  c.map (e.prodCongr (Equiv.refl Bool)).toEmbedding

private theorem move_models {V W : Type*} (e : V ≃ W) (c : Clause V) (v : W → Bool) :
    clauseModels (move e c) v ↔ clauseModels c (v ∘ e) := by
  constructor
  · rintro ⟨_,hm,hv⟩
    rcases Finset.mem_map.mp hm with ⟨l, hl, rfl⟩
    exact ⟨l,hl,hv⟩
  · rintro ⟨l,hl,hv⟩
    exact ⟨_,Finset.mem_map.mpr ⟨l,hl,rfl⟩,hv⟩

private theorem mem_back {V W : Type*} (e : V ≃ W) (l : V × Bool) (c : Clause W) :
    l ∈ move e.symm c ↔ (e l.1,l.2) ∈ c := by
  rcases l with ⟨v,b⟩
  constructor
  · intro hl
    obtain ⟨⟨w,a⟩,hw,eq⟩ := Finset.mem_map.mp hl
    change (e.symm w,a) = (v,b) at eq
    cases eq
    simpa using hw
  · intro hl
    exact Finset.mem_map.mpr ⟨(e v,b),hl,Prod.ext (e.symm_apply_apply v) rfl⟩

/-- Discard duplicate input clauses and relabel the grid variables by Fin n.
    Enumerate each output's distinct clauses once when passing back to the
    indexed-clause formalization. -/
private theorem convert_cover {t h m D M : ℕ}
    (F : GridFamily.CNF t h m) (e : GridFamily.Variable t h ≃ Fin (Fintype.card (GridFamily.Variable t h)))
    (cover : Cover (Finset.univ.image (fun q => move e (F q))) D M) :
    GridSparsification.HasCover F D M := by
  classical
  obtain ⟨G,hG,hwidth,hocc⟩ := cover
  let m' (o : Fin M) := Fintype.card ↥(G o)
  let list (o : Fin M) : Fin (m' o) ≃ ↥(G o) := (Fintype.equivFin _).symm
  let G' (o : Fin M) (q : Fin (m' o)) := move e.symm (list o q).1
  have inEquiv (v : GridFamily.Assignment t h) :
      GridFamily.models F v ↔ models (Finset.univ.image (fun q => move e (F q))) (v ∘ e.symm) := by
    constructor
    · intro hv c hc
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
      apply (move_models ..).2
      simpa [Function.comp_def,clauseModels,GridFamily.clauseHolds] using hv q
    · intro hv q
      have hc := (move_models ..).1 (hv _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
      simpa [Function.comp_def,clauseModels,GridFamily.clauseHolds] using hc
  have outEquiv (v : GridFamily.Assignment t h) (o : Fin M) :
      models (G o) (v ∘ e.symm) ↔ GridFamily.models (G' o) v := by
    constructor
    · intro hf q
      exact (move_models ..).2 (hf _ (list o q).property)
    · intro hf c hc
      let i : ↥(G o) := ⟨c,hc⟩
      have hi := (move_models ..).1 (hf ((list o).symm i))
      simpa [G',i] using hi
  refine ⟨m',G',fun v => (inEquiv v).trans ((hG _).trans (exists_congr (outEquiv v))), ?_, ?_⟩
  · intro o q
    simpa only [G',move,Finset.card_map] using hwidth o _ (list o q).property
  · intro o l
    apply le_trans _ (hocc o (e l.1,l.2))
    let s := Finset.univ.filter (fun q => l ∈ G' o q)
    let dst := (G o).filter (fun c => (e l.1,l.2) ∈ c)
    let f (q : ↥s) : ↥dst :=
      ⟨(list o q.1).1,Finset.mem_filter.mpr ⟨(list o q.1).property,
        (mem_back e _ _).1 (Finset.mem_filter.mp q.property).2⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply (list o).injective
      apply Subtype.ext
      exact congrArg (fun z : ↥dst => z.val) hab
    change s.card ≤ dst.card
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Any standard same-variable sparsifier on numbered variables satisfies
    the weaker hypotheses needed by the explicit grid family. -/
theorem to_grid {D : ℕ} {ε : ℝ} (hyp : SparsifiesAt D ε) :
    GridSparsification.SparsifiesAt D ε := by
  classical
  obtain ⟨C,p,hC,all⟩ := hyp
  intro h _
  refine ⟨C,p,hC,?_⟩
  obtain ⟨N₀,large⟩ := Filter.eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop N₀] with t ht
  intro m F width
  let n := Fintype.card (GridFamily.Variable t h)
  let e : GridFamily.Variable t h ≃ Fin n := Fintype.equivFin _
  have ht' : N₀ ≤ n := by
    dsimp [n]; rw [GridFamily.variable_card]
    exact ht.trans (Nat.le_mul_of_pos_right _ (by omega))
  let input := Finset.univ.image (fun q => move e (F q))
  have small : ∀ c ∈ input, c.card ≤ 3 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨q,_,rfl⟩
    simpa only [move,Finset.card_map] using width q
  obtain ⟨M,cover,bound⟩ := large n ht' input small
  refine ⟨M,convert_cover F e cover,?_⟩
  have nreal : (n:ℝ) = (1+2*(h:ℝ))*t := by
    dsimp [n]; rw [GridFamily.variable_card]; push_cast; ring
  rw [nreal] at bound
  have epow : (2:ℝ)^(ε*((1+2*(h:ℝ))*t)) = ((2:ℝ)^(ε*(1+2*(h:ℝ))))^t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rwa [epow] at bound

/-- Numbered-variable form of the finite-ε lower bound. -/
theorem quadratic_lower {D : ℕ} {ε : ℝ} (he : 0 < ε) (hyp : SparsifiesAt D ε) :
    (max 0 (Real.logb 2 (18/17)/ε - 3))^2/8 ≤ (D:ℝ) :=
  GridSparsification.quadratic_lower he (to_grid hyp)

/-- Numbered-variable form of the reciprocal-square asymptotic obstruction. -/
theorem reciprocal_square {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ Real.logb 2 (18/17)/6) (hyp : SparsifiesAt D ε) :
    (Real.logb 2 (18/17))^2/32 ≤ (D:ℝ)*ε^2 :=
  GridSparsification.reciprocal_square he small (to_grid hyp)

/-- A proper clause contains at most one sign of each variable. -/
def Proper {V : Type*} (F : Formula V) : Prop :=
  ∀ c ∈ F, ∀ v, (v,true) ∈ c → (v,false) ∉ c

/-- Here n is exactly the number of occurring variables. -/
def UsesAll {V : Type*} (F : Formula V) : Prop :=
  ∀ v, ∃ c ∈ F, ∃ b : Bool, (v,b) ∈ c

/-- The output-count assumption is required only for proper inputs in which
    every numbered variable occurs. Outputs may use any width-three clauses. -/
def ProperSparsifiesAt (D : ℕ) (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Formula (Fin n), Proper F → UsesAll F → (∀ c ∈ F, c.card ≤ 3) →
      ∃ M : ℕ, Cover F D M ∧ (M:ℝ) ≤ C*(1+(n:ℝ))^p*(2:ℝ)^(ε*n)

private theorem has_source {t h : ℕ} (i : Fin t) (p : RectangleBarrier.Index h) :
    ∃ q, GridFamily.input t h q = GridFamily.sourceClause i p := by
  let idx : Fin t × RectangleBarrier.Index h ≃ Fin (t*(h*h)) :=
    ((Equiv.refl (Fin t)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨idx (i,p), ?_⟩
  change GridFamily.sourceClause (idx.symm (idx (i,p))).1 (idx.symm (idx (i,p))).2 = _
  simp

private theorem source_used {t h : ℕ} (hp : 0 < h) (v : GridFamily.Variable t h) :
    ∃ q, ∃ b : Bool, (v,b) ∈ GridFamily.input t h q := by
  rcases v with ⟨i,v⟩
  let zero : Fin h := ⟨0,hp⟩
  cases v with
  | none =>
    obtain ⟨q,hq⟩ := has_source i (zero,zero)
    exact ⟨q,false,by simp [hq,GridFamily.sourceClause]⟩
  | some u =>
    rcases u with ⟨j,b⟩
    cases b with
    | false =>
      obtain ⟨q,hq⟩ := has_source i (j,zero)
      exact ⟨q,true,by simp [hq,GridFamily.sourceClause]⟩
    | true =>
      obtain ⟨q,hq⟩ := has_source i (zero,j)
      exact ⟨q,true,by simp [hq,GridFamily.sourceClause]⟩

private theorem source_proper {t h : ℕ} (i : Fin t) (p : RectangleBarrier.Index h)
    (v : GridFamily.Variable t h) :
    (v,true) ∈ GridFamily.sourceClause i p → (v,false) ∉ GridFamily.sourceClause i p := by
  intro hl hn
  simp [GridFamily.sourceClause] at hn
  subst v
  simp [GridFamily.sourceClause] at hl

private theorem proper_grid_cover {D : ℕ} {ε : ℝ} {t h : ℕ} (hp : 0 < h)
    (C : ℝ) (p : ℕ)
    (oracle : let n := Fintype.card (GridFamily.Variable t h)
      ∀ F : Formula (Fin n), Proper F → UsesAll F → (∀ c ∈ F, c.card ≤ 3) →
        ∃ M : ℕ, Cover F D M ∧ (M:ℝ) ≤ C*(1+(n:ℝ))^p*(2:ℝ)^(ε*n)) :
    ∃ M : ℕ, GridSparsification.HasCover (GridFamily.input t h) D M ∧
      (M:ℝ) ≤ C*(1+(1+2*(h:ℝ))*t)^p*((2:ℝ)^(ε*(1+2*(h:ℝ))))^t := by
  classical
  let n := Fintype.card (GridFamily.Variable t h)
  let e : GridFamily.Variable t h ≃ Fin n := Fintype.equivFin _
  let f := GridFamily.input t h
  let input := Finset.univ.image (fun q => move e (f q))
  have proper : Proper input := by
    intro c hc v hl hn
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
    have pos := (mem_back e.symm (v,true) _).mp hl
    have neg := (mem_back e.symm (v,false) _).mp hn
    exact source_proper _ _ _ pos neg
  have used : UsesAll input := by
    intro v
    obtain ⟨q,b,hm⟩ := source_used hp (e.symm v)
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ q),b,(mem_back e.symm (v,b) _).mpr hm⟩
  have width : ∀ c ∈ input, c.card ≤ 3 := by
    intro c hc
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
    simpa only [move,Finset.card_map] using (GridFamily.input_width t h q).le
  obtain ⟨M,cov,bd⟩ := oracle input proper used width
  refine ⟨M,convert_cover f e cov,?_⟩
  have nreal : (n:ℝ) = (1+2*(h:ℝ))*t := by
    dsimp [n]; rw [GridFamily.variable_card]; push_cast; ring
  change (M:ℝ) ≤ C*(1+(n:ℝ))^p*(2:ℝ)^(ε*n) at bd
  rw [nreal] at bd
  have epow : (2:ℝ)^(ε*((1+2*(h:ℝ))*t)) = ((2:ℝ)^(ε*(1+2*(h:ℝ))))^t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rwa [epow] at bd

theorem rate_proper {D h : ℕ} {ε : ℝ} (hp : 0 < h) (hh : 2*D ≤ h*h)
    (hyp : ProperSparsifiesAt D ε) :
    Real.logb 2 (18/17) ≤ ε*(1+2*(h:ℝ)) := by
  obtain ⟨C,p,hC,all⟩ := hyp
  obtain ⟨N₀,large⟩ := Filter.eventually_atTop.mp all
  let v : ℝ := 1+2*(h:ℝ)
  have vpos : 0 ≤ v := by dsimp [v]; positivity
  let base : ℝ := (2:ℝ)^(ε*v)
  have bpos : 0 < base := Real.rpow_pos_of_pos (by norm_num) _
  apply CoverRate.epsilon
  apply CoverRate.exponential_rate (a:=18/17) (b:=base) (C:=C*(1+v)^p)
    p (by norm_num) bpos.le (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1:ℕ)] with t hN ht
  have hn : N₀ ≤ Fintype.card (GridFamily.Variable t h) := by
    rw [GridFamily.variable_card]
    exact hN.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨M,⟨counts,G,modelsEq,width,deg⟩,bd⟩ := proper_grid_cover hp C p (large _ hn)
  have cov u := (GridFamily.models_input u).symm.trans (modelsEq u)
  have lower := GridSparsification.grid_outputs hh hp counts G cov
    (fun o i => deg o ((i,none),false)) width
  have tr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have poly : 1+v*t ≤ (1+v)*t := by linarith only [tr]
  change (M:ℝ) ≤ C*(1+v*t)^p*base^t at bd
  calc
    (18/17:ℝ)^t ≤ _ := lower.trans bd
    _ ≤ C*((1+v)*t)^p*base^t := by gcongr
    _ = (C*(1+v)^p)*((t:ℝ)^p*base^t) := by rw [mul_pow]; ring

/-- Lower bound with proper inputs and n equal to their actual support size. -/
theorem quadratic_lower_proper {D : ℕ} {ε : ℝ} (he : 0 < ε) (hyp : ProperSparsifiesAt D ε) :
    (max 0 (Real.logb 2 (18/17)/ε - 3))^2/8 ≤ (D:ℝ) := by
  let h := Nat.sqrt (2*D)+1
  have room : 2*D ≤ h*h := (Nat.lt_succ_sqrt _).le
  have root : (Nat.sqrt (2*D):ℝ) ≤ Real.sqrt (2*D) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' (2*D)
  have hi : (h:ℝ) ≤ Real.sqrt (2*D)+1 := by dsimp [h]; push_cast; linarith
  exact CoverRate.quadratic he hi (rate_proper (by dsimp [h]; omega) room hyp)

/-- The reciprocal-square rate already holds on the proper, full-support domain. -/
theorem reciprocal_square_proper {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ Real.logb 2 (18/17)/6) (hyp : ProperSparsifiesAt D ε) :
    (Real.logb 2 (18/17))^2/32 ≤ (D:ℝ)*ε^2 := by
  let c := Real.logb 2 (18/17)
  change ε ≤ c/6 at small
  have h := quadratic_lower_proper he hyp
  change (max 0 (c/ε-3))^2/8 ≤ (D:ℝ) at h
  have lower : c/(2*ε) ≤ c/ε-3 := by field_simp; nlinarith only [small]
  have left : 0 ≤ c/(2*ε) := by
    have hc : 0 ≤ c := by linarith
    positivity
  have sq := pow_le_pow_left₀ left (lower.trans (le_max_right 0 (c/ε-3))) 2
  rw [div_pow] at sq
  have den : 0 < (2*ε)^2 := by positivity
  have cleared := (div_le_iff₀ den).mp sq
  have both := mul_le_mul_of_nonneg_right (show (max 0 (c/ε-3))^2 ≤ 8*(D:ℝ) by linarith) den.le
  change c^2/32 ≤ (D:ℝ)*ε^2
  nlinarith only [cleared.trans both]

end Phase3.StandardModel
