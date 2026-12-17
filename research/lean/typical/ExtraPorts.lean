import AdviceTests
import SelectAddress

/-!
# Lifting a circuit to extra ports, and eliminating uniquely checked internal ports
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}


def feed (π : X → Ω) (x : Bit Ω) : Bit X := x ∘ π

def rebase (π : X → Ω) (S : Set (Bit Ω)) := feed π '' S

theorem Computes.lift {π : X → Ω} (hs : Computes S T q) (hp : Surjective π)
    {R : Set (Bit X)} (hr : rebase π S ⊆ R) :
    Computes R (rebase π T) q := by
  have hi : Injective (feed π) := fun _ _ h => funext fun ω => by
    obtain ⟨v,rfl⟩ := hp ω
    exact congrFun h v
  obtain ⟨F,hc,hd,t,ht⟩ := hs
  let t' := t ∘ invFun (feed π)
  have he (x) : t' (feed π x) = t x := congrArg t (leftInverse_invFun hi x)
  refine ⟨F.image (feed π),card_image_le.trans hc,?_,t',?_⟩
  · rintro x ⟨u,hu,rfl⟩
    rcases hd hu with h|h
    · exact Or.inl (hr ⟨u,h,rfl⟩)
    exact Or.inr (mem_image_of_mem _ h)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨h,p,d,hp,hd,he'⟩ := ht u hu
  have aux (y : Bit Ω) (hy : y ∈ S ∨ (y ∈ F ∧ t y < t u)) :
      feed π y ∈ R ∨ (feed π y ∈ F.image (feed π) ∧ t' (feed π y) < t' (feed π u)) := by
    rcases hy with hy|⟨h1,h2⟩
    · exact Or.inl (hr ⟨y,hy,rfl⟩)
    exact Or.inr ⟨mem_image_of_mem _ h1,by rwa [he,he]⟩
  exact ⟨h,feed π p,feed π d,aux _ hp,aux _ hd,congrArg (feed π) he'⟩

theorem Named.lift {π : X → Ω} {f : Ω → I} (hf : Named S f q) (hp : Surjective π)
    {R : Set (Bit X)} (hr : rebase π S ⊆ R) : Named R (fun x => f (π x)) q := by
  intro i
  have h := Computes.lift (hf i) hp hr
  exact h.obtain (show _ ∈ rebase π {truth (fun ω => f ω = i)} from ⟨_,rfl,rfl⟩)

def trim (y : Assignment (I ⊕ A)) : Assignment I := y ∘ Sum.inl
def extras (y : Assignment (I ⊕ A)) : Assignment A := y ∘ Sum.inr

theorem trim_surj : Surjective (trim (I:=I) (A:=A)) :=
  fun x => ⟨Sum.elim x (fun _ => false),rfl⟩

theorem extra_base : rebase (trim (I:=I) (A:=A)) (base variableBit) ⊆ base variableBit := by
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  rcases b with b|i
  · exact ⟨.inl b,rfl⟩
  exact ⟨.inr (.inl i),rfl⟩

def join : (I ⊕ A) ⊕ B → I ⊕ (A ⊕ B) := (Equiv.sumAssoc _ _ _)

def shift (P : CNF ((I ⊕ A) ⊕ B)) : CNF (I ⊕ (A ⊕ B)) :=
  substCNF P (fun v => .inr (join v,true))

theorem shift_sat (P : CNF ((I ⊕ A) ⊕ B)) (i : Assignment I) (y : Assignment (A ⊕ B)) :
    Sat (shift P) (Sum.elim i y) ↔
    Sat P (Sum.elim (Sum.elim i (trim y)) (extras y)) := by
  rw [shift,subst_sat]
  apply Iff.of_eq
  apply congrArg (Sat P)
  funext a
  rcases a with (_|_)|_ <;> simp [value,join,trim,extras]

end
end Typical.Circuit
