import BinaryCircuits

/-!
# Acyclic netlists and their semantics without auxiliary choices
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}


def port (x : I → Bool) (y : G → Bool) : Port I G → Bool :=
  Sum.elim (Sum.elim id x) y

def step (x : I → Bool) (y : G → Bool) (r : Rule I G) : Bool :=
  r.1 (port x y r.2.1) (port x y r.2.2)

def Runs (N : Net I G) (x : I → Bool) (y : G → Bool) : Prop :=
  ∀ g, y g = step x y (N.1 g)

def before (t : G → ℕ) (g : G) (p : Port I G) : Prop :=
  ∀ h, p = .inr h → t h < t g

def Ranked (N : Net I G) (t : G → ℕ) : Prop :=
  ∀ g, before t g (N.1 g).2.1 ∧ before t g (N.1 g).2.2

variable {N : Net I G} {i : I → Bool} {s r : G → Bool} {t : G → ℕ}

theorem Ranked.unique (h : Ranked N t) (hs : Runs N i s) (hr : Runs N i r) :
    s = r := by
  funext g
  suffices ∀ l (g : G), t g = l → s g = r g from this (t g) g rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro f hf
    have hp (p : Port I G) (ha : before t f p) : port i s p = port i r p := by
      rcases p with p|u
      · rfl
      · exact ih (t u) (hf ▸ ha u rfl) _ rfl
    rw [hs f,hr f,step,step,hp _ (h f).1,hp _ (h f).2]

def realizes (N : Net I G) (a : I → Bit Ω) (b : G → Bit Ω) (z : Bit Ω) : Prop :=
  ∀ ω, Runs N (fun u => a u ω) (fun g => b g ω) ∧
    port (fun u => a u ω) (fun g => b g ω) N.2 = z ω

theorem wire {F : Finset (Bit Ω)} (hx : x ∈ base a ∪ (F : Set (Bit Ω))) :
    ∃ p : Port I F, (∀ ω, port (fun u => a u ω) (fun g => g.val ω) p = x ω) ∧
      ∀ f, p = .inr f → x = f.val := by
  rcases hx with ⟨u,rfl⟩|h
  · refine ⟨.inl u,?_,by simp⟩
    cases u <;> intro ω <;> rfl
  · exact ⟨.inr ⟨x,h⟩,fun _ => rfl,by simp⟩

theorem choose_net {F : Finset (Bit Ω)} {τ : Bit Ω → ℕ}
    (hr : Ready (base a) F τ) (hz : z ∈ base a ∪ (F : Set (Bit Ω))) :
    ∃ (N : Net I F), Ranked N (fun f => τ f.val) ∧
      realizes N a (fun f => f.val) z := by
  have choose (f : F) : ∃ p : Rule I F,
      (before (fun g => τ g.val) f p.2.1 ∧ before (fun g => τ g.val) f p.2.2) ∧
      ∀ ω, f.val ω = step (fun u => a u ω) (fun g => g.val ω) p := by
    suffices aux : ∀ x : Bit Ω, (x ∈ base a ∨ (x ∈ F ∧ τ x < τ f.val)) →
        ∃ p : Port I F, before (fun g => τ g.val) f p ∧
          ∀ ω, port (fun u => a u ω) (fun g => g.val ω) p = x ω by
      obtain ⟨h,x,y,hx,hy,he⟩ := hr f.val f.property
      obtain ⟨px,hrx,hex⟩ := aux _ hx
      obtain ⟨py,hry,hey⟩ := aux _ hy
      refine ⟨(h,px,py),⟨hrx,hry⟩,fun ω => ?_⟩
      change f.val ω = h (port _ _ px) (port _ _ py)
      rw [hex, hey]
      exact congrFun he.symm ω
    intro u hu
    rcases hu with ⟨v,rfl⟩|⟨h,h'⟩
    · refine ⟨.inl v,by simp [before],?_⟩
      cases v <;> intro ω <;> rfl
    exact ⟨.inr ⟨u,h⟩,by simpa [before] using h',fun _ => rfl⟩
  choose p hp hq using choose
  obtain ⟨o,ho,-⟩ := wire hz
  exact ⟨(p,o),hp,fun ω => ⟨fun g => hq g ω,ho ω⟩⟩

end
end Typical.Circuit
