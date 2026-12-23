import BlockSigns

/-!
# Prime implicants of tautology-free signed formulas
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

variable {L M K : Graph (Lit V)} {P' Q' R' : Finset (Lit V)}
variable {c' g' f' : Finset (Lit V) → ℝ}

def agrees (x : V → Bool) (R : Finset (Lit V)) := ∀ l ∈ R, x l.1 = l.2

def impliesCNF (L : Graph (Lit V)) (R : Finset (Lit V)) :=
  ∀ x : V → Bool, agrees x R → Satisfies L x

def prime (L : Graph (Lit V)) (R : Finset (Lit V)) :=
  coherent R ∧ impliesCNF L R ∧ ∀ S ⊆ R, impliesCNF L S → S = R

def primes (L : Graph (Lit V)) (W : Finset V) :=
  (literals W).powerset.filter (prime L)

omit [DecidableEq V] in
theorem hits_imply (h : meets L R') : impliesCNF L R' := by
  intro x hx E he
  obtain ⟨l,hl,hu⟩ := not_disjoint_iff.mp (h E he)
  exact ⟨l,hl,hx _ hu⟩

omit [DecidableEq V] in
theorem implication (hL : ∀ E ∈ L, coherent E) (hR : coherent R') :
    impliesCNF L R' ↔ meets L R' := by
  refine ⟨?_,hits_imply⟩
  intro him E he hd
  let x (v : V) := decide ((v,true) ∈ R' ∨ (v,false) ∈ E)
  have hx : agrees x R' := by
    rintro ⟨v,s⟩ hs
    cases s
    · have ht : (v,true) ∉ R' := fun h => hR v h hs
      simp [x,ht,disjoint_right.mp hd hs]
    simp [x,hs]
  obtain ⟨⟨v,s⟩,hs,hv⟩ := him x hx E he
  cases s
  · simp [x,hs] at hv
  simp [x,disjoint_left.mp hd hs,hL E he v hs] at hv

omit [DecidableEq V] in
theorem prime_iff (hL : ∀ E ∈ L, coherent E) :
    prime L R' ↔ coherent R' ∧ minimal L R' := by
  constructor
  · rintro ⟨hr,hi,hm⟩
    exact ⟨hr,(implication hL hr).mp hi,fun S hs ht => hm S hs (hits_imply ht)⟩
  rintro ⟨hr,hi,hm⟩
  refine ⟨hr,hits_imply hi,fun S hs ht => hm S hs ?_⟩
  exact (implication hL (fun v hv hu => hr _ (hs hv) (hs hu))).mp ht

omit [DecidableEq V] in
theorem prime_ready (hL : ∀ E ∈ L, coherent E) (W : Finset V) :
    ready L (literals W) (primes L W) :=
  fun _ hr => ⟨mem_powerset.mp (mem_filter.mp hr).1,
    ((prime_iff hL).mp (mem_filter.mp hr).2).2⟩

end
end Flagship.Containers.Routing.Transversal
