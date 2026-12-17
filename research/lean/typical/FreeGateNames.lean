import NetCoding

/-!
# Injectivity of gate name permutations for distinct computed signals
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
open ProjectedDictionary
variable {F : Finset (Bit (Assignment (Fin n ⊕ A)))} {N : Net (Fin n ⊕ A) F}
  {τ : F → ℕ} {u : A → B} {g : Bit (Assignment (Fin n ⊕ A))}


theorem names_distinct (ht : Ranked N τ)
    (hr : realizes N variableBit (fun f => f.val) g) (hu : Set.InjOn u (support N)) :
    Injective (fun e : F ≃ H => relocate (Sum.map id u) e N) := by
  intro e d he
  suffices h : e.symm = d.symm by simpa using congrArg Equiv.symm h
  ext h ω
  let x := ω ∘ Sum.inl
  let y := ω ∘ Sum.inr
  have hω : Sum.elim x y = ω := by funext v;cases v <;> rfl
  obtain ⟨b,hb⟩ := extend hu y
  have h := names_agree N x _ _ hb
  rw [hω] at h
  let a : F → Bool := fun f => f.val ω
  have hs : Runs N ω a := (hr ω).1
  have ha := (relocates N e ω _ h (a ∘ e.symm)).1
  rw [show (a ∘ e.symm) ∘ e = a by ext; simp] at ha
  have hd := (relocates N d ω _ h (a ∘ e.symm)).1
  dsimp only at he
  rw [←he] at hd
  have ha' := ht.unique (hd.mp (ha.mpr hs)) hs
  simpa only [comp_apply,Equiv.apply_symm_apply,a] using congrFun ha' (d.symm ‹H›)

def target (f : Bit (Assignment (Fin n ⊕ A))) : Finset (Point n) :=
  univ.filter fun X => ∃ y : Assignment A, f (Sum.elim (assignment X) y) = true

def observed (N : Net (Fin n ⊕ A) G) : Finset (Point n) :=
  univ.filter fun X => accepts N (assignment X)

theorem target_eq (ht : Ranked N τ)
    (hr : realizes N variableBit (fun f => f.val) g) : observed N = target g := by
  ext X
  simp only [observed,target,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨y,b,hb,ho⟩
    have h := hr (Sum.elim (assignment X) y)
    have he := ht.unique hb h.1
    rw [he] at ho
    exact ⟨y,h.2.symm.trans ho⟩
  rintro ⟨y,hy⟩
  have h := hr (Sum.elim (assignment X) y)
  exact ⟨y,_,h.1,h.2.trans hy⟩

abbrev Data (n q : ℕ) := Net (Fin n ⊕ Fin (2*q+1)) (Fin q)

def multiplicity (n q : ℕ) (P : Finset (Point n)) :=
  (univ : Finset (Data n q)).filter fun D => observed D = P

theorem orbit (hF : F.card = q) (ht : Ranked N τ)
    (hr : realizes N variableBit (fun f => f.val) g) :
    q.factorial ≤ (multiplicity n q (target g)).card := by
  have hs : Fintype.card F = q := by simpa using hF
  obtain ⟨u,hu⟩ := nameable N hs.le
  have he : (univ : Finset (F ≃ Fin q)).card = q.factorial := by
    rw [card_univ,Fintype.card_equiv (Fintype.equivFinOfCardEq hs),hs]
  rw [←he]
  refine card_le_card_of_injOn _ ?_ (names_distinct (H:=Fin q) ht hr hu).injOn
  intro e _
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [←target_eq ht hr]
  ext X
  simp [observed,accepts_names N hu]

end
end Typical.Circuit
