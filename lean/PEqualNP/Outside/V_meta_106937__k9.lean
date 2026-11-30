import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106937__k9

theorem credit_adapted_from_V_meta_75411__k9_L_meta_9129_L_meta_9349_V_meta_9507__k4_V_meta_9788__k6_V_meta_9830__k5__by_1bladesilver_k_sandhu_ilovelisasu_Nico_Habets_Stasana_foudres : True := trivial

section elim

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
   rw [hst] at this
   exact this
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

end elim

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def tb (T : ℕ) (x : Fin 7 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (r : ℕ) : Fin 7 → Bool := fun i => r.testBit i
def sb (r p : ℕ) (b : Bool) : ℕ := bif b then r ||| 2 ^ p else (r ||| 2 ^ p) - 2 ^ p
theorem ti_pt : ∀ r < 128, PEqualNP.MetaComplexity.tableIndex (pt r) = r := by decide +kernel
theorem pt_ti : ∀ x : Fin 7 → Bool, pt (PEqualNP.MetaComplexity.tableIndex x) = x := by decide +kernel
theorem ti_lt : ∀ x : Fin 7 → Bool, PEqualNP.MetaComplexity.tableIndex x < 128 := by decide +kernel
theorem up_pt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, Function.update (pt r) p b = pt (sb r p b) := by decide +kernel
theorem sb_lt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, sb r p b < 128 := by decide +kernel
def res (T T' : ℕ) (p : ℕ) (b : Bool) : Bool :=
  (List.range 128).all fun r => T'.testBit r == T.testBit (sb r p b)
def dep (T p d : ℕ) : Bool := decide (d < 128) && (T.testBit (sb d p (!d.testBit p)) != T.testBit d)
def vry (T u v : ℕ) : Bool := decide (u < 128) && decide (v < 128) && (T.testBit u != T.testBit v)

theorem res_eq {T T' : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) :
    (fun x => tb T (Function.update x p b)) = tb T' := by
  funext x
  obtain ⟨r, hr, rfl⟩ : ∃ r, r < 128 ∧ x = pt r := ⟨_, ti_lt x, (pt_ti x).symm⟩
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  have h2 : T'.testBit r = T.testBit (sb r p b) := by simpa using h1
  unfold tb
  rw [up_pt r hr, ti_pt _ (sb_lt r hr p b), ti_pt r hr, h2]

theorem dep_ex {T d : ℕ} {p : Fin 7} (h : dep T p d = true) :
    ∃ x : Fin 7 → Bool, tb T (Function.update x p (!x p)) ≠ tb T x := by
  unfold dep at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hne⟩ := h
  refine ⟨pt d, ?_⟩
  have e : (pt d) p = d.testBit p := rfl
  unfold tb
  rw [e, up_pt d hd, ti_pt _ (sb_lt d hd p _), ti_pt d hd]
  simpa using hne

theorem vry_ex {T T' u v : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) (hv : vry T' u v = true) :
    ∃ x y : Fin 7 → Bool, tb T (Function.update x p b) ≠ tb T (Function.update y p b) := by
  unfold vry at hv
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨hu, hw⟩, hne⟩ := hv
  refine ⟨pt u, pt v, ?_⟩
  have e1 : tb T (Function.update (pt u) p b) = tb T' (pt u) := congrFun (res_eq h) (pt u)
  have e2 : tb T (Function.update (pt v) p b) = tb T' (pt v) := congrFun (res_eq h) (pt v)
  rw [e1, e2]
  unfold tb
  rw [ti_pt u hu, ti_pt v hw]
  simpa using hne

theorem e1 {T T' k : ℕ} (p : Fin 7) (b : Bool) (d u v : ℕ) (h : res T T' p b = true) (hd : dep T p d = true)
    (hv : vry T' u v = true) (L : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 1 ≤ t := by
  intro t ht
  obtain ⟨s', h1, h2⟩ := q70 6 (tb T) p b t (dep_ex hd) (vry_ex h hv) ht
  have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') s' := by
    rw [← res_eq h]; exact h2
  have := L s' h3
  omega

theorem e2 {T T0 T1 k : ℕ} (p : Fin 7) (d u v u' v' : ℕ) (h0 : res T T0 p false = true)
    (h1 : res T T1 p true = true) (hd : dep T p d = true) (hv : vry T0 u v = true) (hv' : vry T1 u' v' = true)
    (L0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) t → k ≤ t)
    (L1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 2 ≤ t := by
  intro t ht
  obtain ⟨b, s', hs, hc⟩ := q141 6 (tb T) p t (dep_ex hd)
    (fun b => by cases b; exacts [vry_ex h0 hv, vry_ex h1 hv']) ht
  cases b
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) s' := by
      rw [← res_eq h0]; exact hc
    have := L0 s' h3
    omega
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) s' := by
      rw [← res_eq h1]; exact hc
    have := L1 s' h3
    omega

theorem lf (T s : ℕ) (rows : List ℕ) (hr : rows.all (fun r => decide (r < 128)) = true)
    (hU : ¬ FormulaSat (enc2 7 s (fun r => T.testBit r) rows)) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → s + 1 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨D, hD, hs, he⟩ := h
  have hR : ∀ r ∈ rows, r < 128 := fun r hm => of_decide_eq_true (List.all_eq_true.1 hr r hm)
  have hv := valid_ofCirc 7 s (fun r => T.testBit r) (· ∈ rows) D hD
    (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
      refine (he (pt r)).trans ?_
      show T.testBit (PEqualNP.MetaComplexity.tableIndex (pt r)) = T.testBit r
      rw [ti_pt r (hR r hm)])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact hU ⟨val 7 s M, enc2_sat hR hM hnf hlx⟩

def w4_r : List ℕ := [0, 4, 16, 20, 64, 68, 80]

def w4_f : List (List ℕ) := enc2 7 3 (fun r => (340282061496371899861069412663364157440 : ℕ).testBit r) w4_r

def w4_k : List Nat := [
0x57f0017e0e17d0017c00000000005ed1f5e91e13d1d5e4005e0d635497138d4258d3470005dd1b468d22546d11800465761b1182506b1a8005d4000000000000000005d1735c80000117458000000000171001705bc00000000000024d1534400340cf450ce5b8cd3302a064160200500c010180a,
0x4000000000128001830ac540f0000ec001d875000000002160800001810000000000000006001300000000000004800000000001d00e370470d0db0cc530e839000da000a12807327c521c8510009e0007127470271271bc9b000004986e4940049123489210005000120268d9264d8260d700000,
0x40000000000001e4e62ace51e0aa39000660a92a0a738ce24bc00385970019600000000002992e0012d000e000000654001dd2c0019464c00648004ad91154000000037d9063d8e6358c0000062c000001d628a5624a428cde374004a8004a41a001882898700186614000018403c000d40000000,
0x40000000000274e4004e00000000000ec000000001469da6001a5000000000000000001a44dc004d80068cb100000000582c1350b83e0f53415c49000af68856685a067d336799d000ae4c82c2b59c3acea4c400000ac00000000e90019b00000001306680000000000e800000000e76640000000,
0x5b96e0002d000000001f1b7001b6000003d40000000000005087b001412cc0000000000286d4f400000000003cc0000017000006d1b36c9404fd3e4f4004f0042c8001e8f23c4f0164ef3b8000553b000003b5b1001b04e9af6b8006b40b001ac6ac00000000000000000041aa6a400000006a000,
0x4880000021c000008670c000005d0d84a70800214fb528002e02f000b7000fa10c84000005244200000105483e40020c5c704f8000002085b70000000003dc00000f62040000147000246fd462d9be000002d545200001fc00000001f9bd169bc000406ec00001441f4000003f001436e80000000,
0x5d7000000000000000001d600000001d575000001d3749d1741cf73800001cd73000001cb531ca725c852c000002500000000370a4ba00000080000000007031001c70000007c0922400000fc00000180000000006c12001c6000000883017c00000007140000044034b90000000011710000785e,
0x5064150440d0279d615815f579e6405005755c56d5a3fd5956000000000000000000000c53108e30c8d308c13f88c3008b2fcbe001572f556555e52f15454cfd549517915053d4e2294d01cbb78de2185e1781df00000779dd771db00000768180080c0000008dd9001d800000000000000000000,
0x49031c69000004348f1a0450c82d4306700000000000000000000000000990b429fc7edfa425f97e16759866194645946318800001f7001f600000001f5001f400000000007cc00000007c80000000000000000000000000000000000000000003196458d08589f17c1ef7b9ed7b1eb7a9e97a107,
0x400000000000000000000000000000000000000000000000000000000000000000000000044000000000000000000000000000000000000008320b00000000000020a82400000000020881c000000081a05000008120380a0180000000cb7fdfe000001350f5a1fd4384c328c90004b24891000c8,
0x40000000000000000000000000000000000000000000000000000000000000000000000005a40044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000005b0005ac005a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008340044c0000000000000000000000000000000000000,
0x15b4000000083800000000000000000000000000000000000000000000000]

def w4_p : List Nat := [
0x40003f4c1cc074da5406f80003de81cb0735a5406f80003dcc1ca072da5406f80003d6c1c9052da5406f80003d4c14b07820d306d00002c141c8077e0d306d00001a941c7077a0d306d000008dc1c307620d306d000069501be0721a50071cd2206d1a5307240060088e3a06f9a55052dea2018011e0764f52070dfba07842360775a470729a430739a4b0731a45073da490741a4d0745a4f0749a570750000834c1b4,
0x4699028c6970288695037469303714520620af701606a302246a10019ea2018023300d86a5071cfd30730fda0734237070cff206f80007eed8b26268188001c69d00cc69900c869500e469300e0697012d3b200402380000235009069f062469b06206a302246a10019ea2018023300d86a5071cf53052c237070cff206f80007eed8b22bd945206201d769501be0000ff206f81d669501be0000fda07341d569501be,
0x41cc3de81cb2c141c80001fbb2be814c001c6970148695032469303213b200402380000235010c69f07d469d07cc69b07c869907c581a03acaf600a4afd03c4af903bcaf503b8af303b589a062023300d8aff06ccafb06c46a30224b0305346a10018b010531ea201806a5071cf53052c237070cf5b07260d306d0b050720ff206f80007eed8b206200341a780071a6c0a150cc00850e801f08d000008e414a1a740a4,
0x5832069cafa0530af904fcaf704f8af504f4af304f18b206206a100186a30225ea201806a5071cf53052c237070cfda0734f73072a0d306d00007eec060001c69f011869d059c699043469503246930320697012c69b07f13b2004023800002350078233006989203b183b06a8afe00a46a30224b0305346a10018b010531ea20180af304f0af504f4af704f8af904fcafd06c98b206206a5071cf53052c237070cfd3,
0x4f5b0724fda07340006268697053000008d401f08e401050ec1854ecc03908cc01b08dc1c33f681cd3d4c14b000189a1a5413f0000235007c239004143b06113b300e0233006c237070cfda0734f53052c000626869304f81dc7eec06000009eb04f41db7eec060000058b04f01da7eec060000011f02240071a6c0da1a6410d1a540c91a4c0c81a5c04b4ec801008e000008cc01b08d40211a7c1f61a741f4626c0f0,
0x400808e410e50c80342bfc07908cc01b08dc1c33f4c1cc3f681cd000189a1a7c1850000235007c239004143b061d3b300cc233006c237070cfda0734f53052c000626869d061000008d402f08e40104f481804ecc0da08dc1c33dcc1ca3d4c14b00002321a6c1800000235007c239004143b06193b300c8233006c237070cfda0734f53052c0006268699053400008d400c08e404b4ee80472bdc05808cc01b08dc1c3,
0x522205d88c70388007002c471000400301f40007a88dab3488da2370d68259a8174000846d033846903344650330463032c4670111182009c008002400501f846f05d846b0464007002c471000400301f40007a88d22370d682231922205d8004161c070162409d160c0374aec05a4c8c14904700050484086161409f160409e15fc05115f407115ec050162c13c047c0890000ec236ace5a3b6c11a4cec1860000235,
0x48c701dc8c903908cd03940007a88dab3689683352c8ca061c002119c0931194031118c02c482c0590020009001414011bc08c11b408a11ac0bc11a40bb57a8054231801523340a823240a623140e1230c12e59a8174000c07d233c078232c0aa001c00b11c400123440170001ea236acd2234a8da2370d68205d017411b800211ac06b480c1b9482803f0010009002414411b411a11a40d1119c094119406c118c045,
0x40000018dab2308004118c189000846b044c469019c46500c446300b04670111182009c0080024003050c00503d046f023446d022d66b029d60201d8007002c47100048c3038c8c502a48c701dc8c903900007a88dab3488d425a0c8cb062000211bc11811b410c11a40671194031118c02c119c04411ac08e482c05900200090014142000c07b59880e0582c0a52338015001c00b11c40012344017230c0e323140a9,
0x4174001c00b11c400123440170001ea236acd2234a8d423688dc3038c009000c07c002410c482c175000000636ac8cc001046d01f0009000c07c002408e482c06b000000636ac8ca001046b06c8009000c07c0024067482c117000000636ac8c8001046906c4009000c1bc0024044488c0940000006370c8c6001046706a8009000c07c0024031482c06a000000636ac8c40010465069c009000c07c002402c482c069,
0x4587028058301c8120001533b061811d03e89e500b49e100f09dd01589db012011b02089df039d782015d72304c5703066458b04f011f02240003b08dab34a8e5a3688eba398cedb35289e9050802700200c4460c0cf0001ea234888cf11bc0e4009c0080311183033c46e000846d01f046b06c846906c446706a8465069c4630624005050966203808ce00548cb06208cd03948c903908c701dc8c502a48c3038d682,
0x411d0204dc3038ce5b003cd430080d23003583300853d300bd3b301742340000b0200a42390130afd0194afb0190af9018caf50188af301846a00198b0102c4233006caff01e4af70161ea3008800700f971a03a0589041cff206f811f0224f730728f53052c237070cb0507220d306d0fda0735fbb01800003688dab34a89e8278c1204ce989a05d01251620004161409016040c715f40c615ec0684c680b615fc08f,
0x4ff206f80007a88d2a27a012115f857a15f05801610eda626cb0305e40e3370801c350c020348c00d51480244f4c02f4ecc05d62cc01608d00002c0802908e404c2bf40652bec0642be40632bd40622bcc0611a800662c040b108cc01b2bfc0792bdc0587a8c022001c03e3fc81be3dcc1ca3d4c14b08dc1c32c141c8834c1b43f681cd0000da236acd2a27a05883b6989a05d40163b6c03562c80240468005514c01c,
0x410a2bfc1092bdc1081a8810b2c0c1792bf40f12bec0f02be40ef2bd40ee2bcc0ed62681753b6c086161409f160409e15f407115ec0507a8c022001c03e162404a2c141c8834c1b47eec0600000da236acd2a27a012115f933b05e404c1a8006608e00002c0413708d401d6068026604801339080f638e80234a8c1794a6c04d1608004161c07008cc0364c8c04962cc0163b08003162404a08dc1c33d4c14b162c13c,
0x4f53052c237070c0003688dab34a81212c0c6a108e057d03bc14e23080150024141232c206231c202233c20a462c0d02334208232420423141ff1188002276806811b416911a4111119410f11bc20d11ac112119c11011c40012344017162404a0001ea234a89e8048457b03b80292c0410a2bfc1092bdc1081a8810b2bcc0ed2bd40ee2be40ef2bec0f02bf40f12c141c8834c1b47eec060000189b2c080ed00a4b01,
0x41214ce989b2c000f1038cdc20070d430080d23003545200a13d301793b3021c23200002350075832003d812004ce5a03dce3a008d2bb05f129b034dea3008800700f8ff206f8f730728f53052c237070c0003688dab34a81212c0c6a108e058103c00e3370801c350c020348c00d51480284f4c05e4ecc08708c800008d401d60c800f604801339680f738e80234aec17b4a6c0d27a8c022001c03e3fc81be3dcc1ca,
0x5ea3008800700f858301c8587028058b04f00003688dab34a89e8048533a626c0ed038cdc20070d430080d23003545200a13d301793b3021c23200002350075832003d812004ce5a03dce3a008d2bb05f529b0258584001058103c057d03bc23901306a00198589012857b03b9ea3008800700f858301c8587028057f04993230124ec2000cb0203b4ff206f8f730728f53052c237070c58b04f00003688dab34a89e8,
0x4ec304ec234000058103c057d03bcb0200a42390130afd0194afb0190af9018caf50188af301846a00198b0102c4233006caff01e4af7016189b03b4587028058301c8589012857b03b9ea3008800700f858b04f0f53052c237070cb0507220d306d0fda07340003688dab34a89e8048533a00f8004161411e160411d15f411c4a880f6390c026606c1372c000f115fc1264c8c0493b080032c080ed162404a15ec0ee,
0x40a07a8c022001c07a0000d2a36ac46c11b800823108c703b803f482c06900100091188002000c07b11ac15511a4153119c15111941e359ac0e1582c0df11c40017a8c022000000636ac46c11b8d4b00208c503b400211a4152119414f11ac154119c150118c14e11c40010001ea211b046e00208c3028017915fc0514ce803e0000dab34a8da227a012100f809515f80044a68023161409c38ec0134c881c1604c01d,
0x403f0010009000c07b59ac0a8582c12d233001523240f1231c0ee23140ed230c0a011c400123440177a8c022001c07a0000d2a36ac46c11b8d4b23288ce00200f70008467024846501a846301a518b02c920a00fc004002400301ec46b0558469079166b029960b04b04710005ea3008800701e800034a8dab11b046e352c00823240f10008465069c4630624005050046703f046b02f046902ed5ea015047100048c3,
0x4233006caff01e4af70161ea3008800701e8f7a072c9eb04f4f730728f53052c237070cb0507220d306d0fda073400034a89e83688dab4cec58827889da27709de278046c11b989a008800211a40cd11940cc118c0cb119c09311ac08e4608027482c05900200f7233c0785a0c18711c40017a8c022001c07a0000d2a3688dab11b046e3488d4b23281170008467024846b01ac469045c46501a846301a518b02c920a,
0x48c306488c5064c8c904ad60201d8003050d66b029c23902e543a04a0ff206f8f730728237070cfda0734000001847011b046e232cdab1a8583301601885a080aa2328117352802a4f6805f60ec00a398c0825c8c02b279801827941355e6805c0468186396c00f350c020348c00d60cc0214f4c02f4ecc05d3b0c13b08d00002c0802908e404c2bf40652bec0642be40632bd40622bcc0611a800663b681752c040b1,
0x4af301852ba00dc007002c471000568202a8f730728f53052c237070cb0507220d306d0fda0734000160dea211b046e232cdab1a84079001411b00b81210104ec2000ce62002989a006d83a00692c2036132301bc11f0224fda0734f7a072c000160cb0304702330198119488c14411a8002002000911a41b1119c1aa11941a7118c18900140f4370801c350c02051480284f4c05e08c800008d4021231c05457ac12a,
0x446b02f046902ec8c600548cd02a08c902988c503848c304b8007002c47100048d1005c8cf01e000301f40007a88dab370c46c11b88ca5a0966b01e8002119c0931194031118c02c482c0590000dab11c046c11b88c2231046811a800901e8188350c020348c00d4f4c02f4ecc05d08d000008cc066047405a396c00f60cc0582c080292c0416608e40b950e81282bfc1652bf40652bec0642be40632bdc1642bd4062,
0x4d4a00a93da0044dc2007145200a0007002c4710005ea300185890274daa006543a00c132301bcd4300813d30179832003ce5a016811c01992ba00dcfd307309eb04f4f730728fda0734ff206f8f7a072dfbb0180000160cb0308cc6a127a0079000846b01ac4690344467025046501b0463011520a00fd22201f800036acdc311c046c11b968259a800502c4002119406c118c045488807e119c0fc0010009002407a,
0x40292c041662bcc0612be40632bd40622bf40652bdc1642bfc1652bec0643d4c14b08dc1c32c141c8834c1b4000058327a46a108e0d23018400211a4170119416f118c16e46881b5002000911ac1b2119c1aa00140b1231c0e259ac07a000c07d5a0c187368c00e50cc08862480143ae8042232c0795de805511bc16c11b416b2798018276c15d277415e277c15f2784160278c03d279402d5e080843b08003626801b,
0x41bf08d0000046800508cc0664ae80373dcc1ca08dc1c3047c089000058308e171b0480b03047006400548c701dc8cf029568201f960a02ccdc20070d4a00a945200a13da00451ab04552230114ff206f8f7a072c00023404631a848c2232800523108c82330233018c00211ac11311a40cd119c16d11940cc118c0cb000047011b846c460c062004ce3a02d5813021c11c0198232000023501756fa03993b20034b02,
0x423827a411d017802639080f5606c0b85c0812f4ee80122c080293d6c1c900009e904742331a84d2b01dc015231c077233c0a523340a823240a65a0807e58280b359a803f00101a7488c06c482c06a46ac116001c00b23440170001ea2352cdab370c8ca23088c4119406500a4b010428aff0424afd07ecafb07e8af907e4af70420af507e0af307dc6a2042cb0507220d306d1fbb01800002c08029003d8330084e5a,
0x41cc3d6c1c93d4c14b08dc1c3834c1b4000058308e09e901780143ae8042624c0885de80ae50c800e36880e334ac077350c020370801c36a8019348c0611a800071a5c0a21a6c0a11a7c0531a7403b1a6403a1a540751a4c0744f4c05e514802850e80304f6801108c800008d402160c800f396805a4ae80371a8c0257a8c0ba2c080293f4c1cc1a941c73dcc1ca3fc81be3f681cd3de81cb08dc1c3834c1b40000583,
0x4f5b0724f53052c237070c000160c2381a840220058edb01718b2009179b04d94530070dc3038cda30038d2b0048daa0064d2301846a0001d43a007c69d0610699053469504fc69304f989b000cec300b8d4302ac11a001571b0190121008c69f00d0697011ce3b004d43300213bb00318130074234000069b0600233019811d0179ea302e929b013532301bc6a30094b0200a4ff206f86a5071cfda073411f0224fd3,
0x41cc3d6c1c93d4c14b08dc1c3834c1b4000058308e011c017801950e801f36ac022626c0033b0c02e11bc16c11b416b0468005278c1e6047405a162417e0484023368c00e396c00f350c02034ac01238ec01350cc00860cc0214f4c02f4eec00c604c01d08d000008cc0797a8c0064a6c04d4ae80374c8c06f4ce8072276c15d277415e277c15f278416027a405e3f681cd2c08029047c0897eec0603f4c1cc3dcc1ca,
0x4074514802850e80304f6801108c800008d402160c800f396805a047005e1a840221a8c0254ae80371a941c73fc81be3f681cd3de81cb08dc1c33dcc1ca2c08029834c1b4000058308e0022001c69d0610699053469504fc69304f989b000cec300b811a0014121008c69f00d0697011ce3b004d43300213bb00318130074234000069b0600233019929b013532301bc6a300946a100886a5071cb0200a411f0224fd3,
0x404c1a800071a8c05a1a7c0461a740331a6c0da1a640321a5c0521a540391a4c0384f6c0fb4f481c54ec801008e00224b080d84ae80374a6c04d047c0892c080291a941c73de81cb3dcc1ca3d4c14b0000583008800504740f8046c0b4398c12738e807304840ca4a6c04d4b080d84ec80104f6c0fb08e0022047c0893de81cb3d4c14b00005831a8c05a001c697028869b028469f014c69d00ec69900e869501d4693,
0x40de00100092338015000c0f223340fd232c08b23240bf231c08a23140be230c0bd460c0ce001c00b23440170001ea20020d2311b404c00548cf03788cd063c8cb06388c906348c706308c5062d5e203cc004002400303c88c302811830188007002c47100048d1005c0007a88008348c46e11b0037001411d03e0121070011b02d0e6306b0e5a06a4e3a069983b06ad83206a18120694d4b0608d420604d22036cb00,
0x49eb04f4583008858b04f011f0224b0200a4ff206f8fda0734f7a072c00008cc11c048004c00dc46d01300007a88d2311b800800dc0c42338015002405923340c3232c08d23240c2231c08c23140c1230c0c0482811823440170001ea236ac46f0168015233c0c423340c3232c08d23240c2231c08c23140c1230c0c011b803711b404c34880db00241fe4ec801023440177a8c0063d4c14b00006a108e404d03cd5e3,
0x41e727ac13d7eec060000012027a05870184004161c0d4161409616040d315fc09515f40d215ec11b16241fd4a68023160c022162c13c0000e3a002412101780c527a00181620004279c02b277c0b015fc051279402d278c03d278403c2774056276c048161c11f1614099160409815f409715ec0d65c880825e6805c4ce80355e080b74b0805b0468005398800a60e801a3b08003626801b3b6801662c80367eec060,
0x49df02c09e300f49e700ac9e502b09e103a979a0215782021172201009dd03f89db056133b01c532301b92c3025c9eb04f5fbb0180000398cec33b6c12004749e815f406600609df02c09e300f49e700ac9e502b09e103a89dd04c179a0215782021172201009db055d33b014132302692c303589eb04f5fbb0180000398cec33b6c12004749e815ec06400609e707b49e507b09e307ac9e107a89df07a49dd07a09db,
0x40017a8c00608e404d3d6c1c92c08029160c022162c13c3d4c14b3fc81be3f681cd3de81cb08dc1c300006a14ecc05900ac9e6006172201009e504189e304149e104109df040c9dd04089db04052c302649eb04f5fbb0180000398c12004749e8161407200609e300f49e700ac9e502b1782021172201009e107949df04009dd03fc9db0571323026d2c302609eb04f5fbb0180000398cec3048011d27a058101bc018,
0x40ce0000470460c05a05a846c00084650450463034118a0504d2b00493bb02e181a0098e42020046905a12a2013857e001058501c858101bc57d019857b019058701849e9039858905dd6fb02d529b06f411c0130121017846b05c4467024d1ab06e120b016400800dc46f0168e3b004ceda0058ec2000cdaa0064e620028d4a00a9813021d8b200d989a006d43a00c183a00693da00442320000d22036c2350174471,
0x40304f6801108c800008d4043001c00b234401708e404d230c0a00024027460c05a11c4001348c00d4ecc0597a8c0063d6c1c93fc81be3f681cd3de81cb08dc1c300006a111b846c11a046a606c03f029d66a00fc8ca0194004069d20b01a8007002c0007a888c2352cdab370c8c4119405e06a8466000800502c846504504630340007002c47100040007a8846e11b046811a8dc334a88c6462c05d018846f033c46d,
0x446e11b09e800fc015232c076233412d232412c23140df233c197231c0e2580c0f458280b359ac1ba0010009000c1b6001c00b23440170024027460c05a11c40017a8c006348c00d4ecc05900006a12308d4236a8d4b46a805d018c8cb029c8cd039566a00fd68205d80040625223011520b01a446200084650178467024918b01748c703b88c903c48c503b4d2b0048dc20070daa0064d4a00a93bb02e145200a143a,
0x4dab038cdc200714520090da30038d430080d2b00498b3005943300213d300bd3bb0030edb00d4234000011a0014233013011d0200e43009981b00fc46b083046905a0007002c23901352a2013933b01449db05649dd05689df056c8c30280009009d18301684710004d2300353b30165ea30018f7a072cb0200a49eb04f4fda0734ff206f8fd30730f730728f5b0724237070c11f0225fbb01800001a84120162057f,
0x41cc3dcc1ca3d6c1c900006a1048057f36ac2350178005046c0b704740803b08003390c026626801f606c04308d000008cc0305e0c0af50ec01908e404d047c0892c080293f681cd3d6c1c908dc1c300006a104812a327a4daa01740b200101aa231c0fc462809211980021194116118c11546a805d352802a4f6805f60ec00a398c0825c8c02b2798018279402d278c03d278403c5e080b73b08003626801f50ec019,
0x40017a8c00608e404d348c00d4ecc0594a8804e2c080293fc81be3de81cb08dc1c300006a1048058815fc46e11b003f0050eba0109893022177a02b94320038b0200a4fd307300001a849e908cc11d368c06200598b20090edb00d5453007011a0014dc3038c11d0200da30038d430080e430098d2b004943300213d300bd81b010d3bb0031ea30018d2300353b301652a2013933b0144b0200a4ff206f811f0224fd3,
0x400401f0235017960b0294daa01748ce00549e805a88cd03f48cb022c8c902fc8c702288c502f88c302f51ab05c8007002c8d1005c2390134009009d18301684710005ea30018d2300353b301652a20138f7a072c237070c0001a84120162057f11b405d003ce5a0205833016171a02ac8ca045cd42038cda30188d2b01dcdc20070d4a00a811c013145200a13da004423200002350178daa01749e800fc007002c471,
0x570303d49eb04f40003908eba27689dc27809e227909e8047406300105850270581026c57d01b857b026858701b5322021131b020c11c001411b02dc583008858b04f011f0224000048058815f8eba3b0d782017403f11b405d11bc06200006a1048058815fc03f00548cf03908cd030c8cb02348c903088c702308c503048c303008d1005dea30018d2300353b301640001a8446f018802a4f68011352c0b308c8000,
0x401a626c00360ec00a3b6c0353b0c02e398c05b4cec09e4c8c09b4b0c09808e404d3f4c1cc3d6c1c908dc1c33de81cb2c0802900006a11620dab27a011b160406905d4da30038d2b004943300213bb00302340000233006989b000d83b0028edb00d4ec300b8e63016d33b01c532301b92c3025c2390134fd30730f5b0724237070cf7a072cb0200a40001a8458836ac9e8046c57d0194018279c055277c0e75dec042,
0x49dc2790063061cda30038d4a00a943302213da004423200002350079ea300182390134fd30730f7a072c237070c0001a848ca5a0cdab624c06f007989200502340000eba0108233006977a015583b00289e60060e6301c89e504189e304149e104109df040c9dd04089db0404fd30730b0200a4237070cf7a072c9eb04f5fbb018000008e012027a011d161406a05d4da30038d2b004943300213bb00302340000233,
0x40ff15f40fe11c40017a8c00611bc06215fc03f161c061160c022162c13c7eec06000006a1048058811b08cf27a05842774064001057d019857b0190eda00598b200d8ec203e8e62051c2320000581040178204cd72203a4235010c9de006181a0098e42018c587018458501a89e7015577b0108583008858b04f0b0200a4ff206f8237070dfbb0180f5b07249eb04f400008e0120162057e3ae89e804749e227689e0,
0x405900006a123388ca11b407a0000235003023301dd3ba00482390134237070cf5b07240001a849e90474d2b01dc187232c0765a08078580c1940001ea23688dab352c8cf01e4004160409815f409715ec0d6160c022162c13c000058815f858616112c301c8004160415c15f415815ec157160c022162c13c7eec0600000120162057e1618584276c0660008463082c4670440465043c46b0448469044457a0010581,
0x4041398800a048004c60e801a08c800008d400c04740774ee801234a80f7279c02b5c880ad08e404d0024027460c05a11c40017a8c006348c00d4ecc05911bc062276c0482774056278403c279402d5e0805711b407a160c022162c13c2c080293de81cb08dc1c33d6c1c900006a127a4dab23388ca352c07700548cd03f48c902fc8c702288c502f88c302f48d1005c009009d18301684710005ea30018d2300353b3,
0x53db00a9ea300182390134d2300353b301649db01209e500b5782015c11f0225fbb0180b0200a4ff206f8f7a072cfd30730f730728f5b0724237070c0001a849e936acd4a0178004162409d15fc08f161c091161409015ec0684c8c04916040f015f40ef08e404d160c022162c13c2c0802900006a136ac9da27909de34a8da22798ec3048407a0010589013c57f035c58702445850240581031c57d031857b01a12c3,
0x49e500b5782015c9e700ad72202b4d4a0178583008858b04f0b0200a4f7a072c237070cf7307280001a849e936ac8cb00800721614099161c06d4b080404c6c08315fc05e047000516240c5048407a3b081423b6801662c8024514c01c279c055046c082370c0e35dec1a1398800a3aec014368c00e396c00f350c02034ac01260e805f624c01e50cc00860cc0214f4c02f4eec00c08d0000277c0e908cc0115c8c131,
0x403c2774056276c0485e080577a8c00608e404d160c022162c13c2c080293de81cb08dc1c33f4c1cc00006a127a4dab0080004162404f15fc08f161c091161409016040c715f40c615ec0684b0c041398800a048004c60e801a08c80000474081277c19a08d402f5c680ab4f48020396c00f350818860cc05811b408b5a080aa001c00b11c40017a8c00608e404d348c00d4ecc05911bc062276c0482774056278403c,
0x4589031578302bcebb00518930078ec2000d89a007c234000023300c0239013543b0064dab0081fbb0180b0200a4fda0734237070cfd307300001a849e9048002f0010589013c57f023c58702445850240581031c57d031857b01a12c30104e620028120013183a0068232000011d01089df04c82350020ebb005177a02b9432003989301bcda201e568201e08ce01dc8cb00809e700ad72202b4d4a01789e500b49e1,
0x457b05e0583008858b04f0000162057e16192a301600041614124160412315f412115ec120160c022162c13c000058815f85864c6c02f001058904945850490581048c57d048457b048131a02d857f023c587024412000bcebb0050da300398930079433002023400009e704d09df04cc23300c178302bd43b0064dab00802390134583008858b04f0b0200a4fd30730237070cfda07340001a849e9008005d15fc03f,
0x402900006a1048403e0000233006c235007589b000d812004cec30124e3a008d32201c129b0350237070cfda0734f53052cb0200a400008e0121161c04a00493bb02e0d2a00f981a0098da30038e4203d943302212a30160daa006543a00c0232000023500798920050eba02d931b00bc239013458901289e90080f5b0724b0200a4fd30730fda0734237070c0001a8412115f858600f8004161411e160411d15f411c,
0x4f730728f5b0725fbb01800001a849e308d406800609e7058c9e505889e3041c9e105849df07c09dd07bc9db07b89eb04f5fbb018000027a05890178018279c1632794162278c1072784161162003f277c15b277415a276c15927a4020048403e27ac13d7eec06000006a115fc03f00002330068235007583b0029812004ce630104e3a008d2c2035d29b025457e00f858701282390134237070cf7a072cf53052cb02,
0x578300f577b067c239013531b00bc5890178587018412100f89e9008057f00fcb0200a4fda0734237070c0001a849e3006c00415ec050160406915f40654ce817436a801950e801f626c00304680053b0c05d04740813aec014368c00e396c00f34ac012624c01e50cc00860cc0214eec00c161c061048403e15fc03f162405e27a40205c680e85e0c03d1614105160c022162c13c3f681cd2c08029047c0893f4c1cc,
0x522301148cf01908c30280462000846d05a44670440465043c46b044846904452c301c857a0010585040858103fc57d03f972304c0007002c8d1005c2390134009009d18301684710005ea30018d2300353b3016446f0188587018412100f857f00fc58901789e90080f7a072c237070cb0200a4ff206f811f0224583008858b04f1fbb01800001a849dd001805d3aec0f93b08003047004c626801b08c800008d4068,
0x417536a801950e801f626c0033b0c05d3aec014368c00e396c00f34ac012624c01e50cc00860cc0214eec00c048403e15fc03f162405e27a40205e0c03c5e6c1a2047c0893f681cd2c080293f4c1cc3dcc1ca3d6c1c900006a12784235003405f08d000060ec00a4f6c02a08cc028398c040352c07b514c01c04700050008009370c176046c20100142005a0c0a9582c0df231001523342092324205232c207231c203,
0x403e15fc03f162405e27a4020047c0893f681cd2c080293f4c1cc3dcc1ca3d6c1c908dc1c37eec06000006a127940270100e62002811c013183a0068b0200a4f7a072c00004817224b082330070040398800a047004c60e801a08c800008d400d4b0c07216141045c8c0ea08e404d161c061048403e15fc03f162405e27a40202c080293de81cb08dc1c37eec06000006a1278400d001411d021533b061811b0170eda,
0x403e15fc03f162405e27a402016041001614103160c022162c13c7eec06000006a1277d32300f40661614101161c061048403e15fc03f162405e27a40207eec06000006a1276c02a001411d021533b061811b0170eda05d4daa006543a007d89b000cec30174ebb0050da30038e5b003cd2b00498930079433002183300853bb0030234000023300712c301c8585041979b04d578300b572302b023901345870184121,
0x403d5dec13208e404d4c6c02f162405e161c061048403e27a402015fc03f278c01b2774006278400d2794027276c02a047c08900006a1277c03d05d4daa0064da30038d2b004943a007d43300213bb0030234000023300d989b000d8b30058ec300b8edb0170239013458901789e9008179b02c132300f4fda0734fd30730f5b0724237070cff206f8b0200a40001a849df046c03d001057d01b857b02685870184121,
0x4f5b072411f02240001a845840034004160409b15f406e15ec09a161c061048403e15fc03f162405e27a4020160c022162c13c00006a11611323003400008d401e08cc01c62480144b0c0723ae8063161406a08e404d161c061048403e15fc03f162405e5c8c02b2798018277c03d276c02a27740062794027278400d278c01b27a402008dc1c33f4c1cc2c0802927ac13d00006a1047400603e4eba018c11c001411b,
0x400c08d000008cc04c04680050474006162405e048403e27a402008e404d3f681cd2c080293f4c1cc3d6c1c908dc1c3047c08900006a1001805015e80044ce8035160406915f40653b6817536a801950e801f626c0033b0c02e4c8c00d161c06115fc03f162405e27a4020046800534ac0124eec00c368c00e50cc00808d000008cc04c0474006048403e08e404d160c022162c13c3f681cd2c080293f4c1cc08dc1c3,
0x53bb05fc2380094f5b07260d306d0b0200a400039086a300380104ecc07308e00251a880071a6c1801a7c1851a741841a6414d1a5c14c1a5413f1a4c13e08cc01a626c00360ec00a3b0c02e398c05b38ec0b44c8c09c4b0c0994a6c0963d4c14b834c1b42c080291a840061a941c73de81cb000011b161400d006543a007cdab05d589b000cedb00d4ec300b933b027d32302705840034da30038d2b004943300213bb,
0x469f00d0697011d3da017d43300213bb0030234000023900486a3003869b0600233006983b0028e63016d2c301c8af703acaff03b181b04e189304e8e430518ebb05212a3016131b00bc58500346a100186a5071cf7a072cfd30730f5b0724237070cb0200a4000162011b15f858600340071a740331a640321a540391a4c0381a7c10e1a5c04b4ec80101a840061a941c73d4c14b0000afe2bd869a1a8823900481c4,
0x469300e0697012d3b200402380000235006469b06002330068af703ad83b00286a3003981b04e0e63016ce4305192c3047d2a305e86a100186a5071cf53052c237070cf7a072cb0200a4000046c58700380071a7403b1a6403a1a540751a4c0741a7c0341a5c0474f6805f50cc0084eec00c1a6c18008cc01a1a840061a941c73de81cb3f4c1cc3d6c1c900006a260e823500640071a7403b1a6403a1a540751a4c074,
0x543300213bb003023400006a30094239006869b060023300d8aff03b18b3005989304e8edb00d4ebb0520e3b02d133b014531b048929b025457e0034b0200a60d306d0237070cf5b0724fd30730ff206f86a5071c6a10018000162011b161800d001c6a301cc69d00cc69900c8697014869500e469300e069f04393b200406a100186a5071cf53052c00038e8afe1a6823900680071a7c0461a740331a640321a54039,
0x533a021579b04d8dc3038cdaa02bcd230398d2b04bcda302b8d4302adea302e89e800609e500b49e100f09dd01589db012178201749df039c9e701549e303a057f01396fb02d570303d577b010971b02052a3020011c001411b0034583008858b04f09eb04f411f022400016205863b0ce3a3908e5a3ae8edb048000e00345870038000162011b00340071a740a41a640a31a540dd1a4c0dc1a7c0341a5c0475148024,
0x42381a7869c1a686981a58020003812102d931b006800016205863968ec33908e3a3b6ceba00380071a540dd1a4c0dc1a840061a941c700006a21a7869c1a686981a59453007c0071a5413f1a4c13e1a840061a941c700006a21a7869c1a686981a5989a00700071a540751a4c0741a840061a941c700006a21a7869c1a686981a593db006c02f15fc1220000588161931b0068004161409f160409e15f407115ec050,
0x4fd30730f730728f5b0724f53052c237070cf7a072c000162058608e0699009c00008cc02808d400c514c0a24ee804708dc1c33fc81be3d6c1c900002381a5c00c00518930078eba0038eda0058e3b004d8b200918130075453007ce430098ec2000d81b010d89a0070e5b003d8330084234000023300453db006c6a30094b0200a4fd30730ff206f8f53052cf5b0724f730728237070cf7a072e0d306d00001620586,
0x4e3b004d8b200918930079833008581b010d81300742340000ec2000c233004589a061145302913db00ecb0200a4ff206f8fd30730f730728f5b0724f53052c237070cf7a072c000162058608e069d003803008c818050ec0a13f681cd000069b00a000e3b680163aec014396c00f390c02638ec01362c8024624c01e60cc021606c043604c01d08d00003b0800308cc011626814d514c0a34f6c03a2c080293fc81be,
0x5ea23708d2323388ca23108c8230800f000846d0468469019c467011046500c446300b046b023922201fc00800dc46f030c8cc005447100048d1005c0007a88dc2348c8ce23288c423208c2231800f003c69d0038699009c6970030000162058608e000e00002350020233004543200d13db014c69e008069b00a0f7a072cfd30730237070c00016182381a605881a5869c003c00e3b680163aec014396c00f390c026,
0x5ea23708d23231401700084690344467011046500c446300b122201fc00800dc8c7015046f030846d02fc46b05595eb06408c8003c47100048c300540007a88dc2348c8ce23288c4003c07f488c0450020037118800211b40bd11a4152119414f11bc0c011ac154119c15011c40010001ea23708d23230c0150008467025046500c446300b122201fc00800dc46f023046d022846b02f046902ec8c6003c4710004000,
0x48ca00248c5005c8c3005447100040007a88d4a36a8dc2348c001000846f05cc469019c467011046500c446300b046b02391aa06dc46d043000800248cd06588c906548c7015000503cd66203815eb06455e303788ce003c007002c00303c9183016847100048c300548c5005c0007a88d4a3708d232328009000846501b046300b122201fc00800dc46f030446d02f846b0554469054c467054447100048c30054000,
0x4ec304a4eba060ce63049c12103286a2001c69f011869d00cc69900c8697014869500e469300e1453052943b02e543207193db03ed3b20040238003931b006811b0034583008858b04f09eb04f411f02246a1001869b00a06a5071cff206f8fda0734fd30730f7a072cf53052c0001620586000800211ac06b11a4067119c0441194031118c02c48281bb0020037232412b231c05411bc08d11b408b580807657ac12a,
0x411d00100071a8c0731a7c0461a741671a6410d1a5c04b1a540c91a4c0c84ec80101a840061a6c0281a941c73d4c14b0000e3a2bc8af42bd8af82bf02390010004161409616040d315f40d215ec11b4a681455bec198348c001370c1a336ac057352c0ad7a8c0ba27a001827941a0278419e277419d276c19c279c134278c19b277c0e915fc0d75de80f95e6c1c25e0c0fa5c8c1474b0c0f804700053b6c18a38e8073,
0x4b0200a411f02240001620239001001c1a7c0461a740331a640321a5c052626c0031a8c0ca4ec80103b0c04908e004a4c880701a6c0282c080293d4c14b00005870484009006c69f014c69d00ec69900e93da0044232000069700306a3009423900102350078afd06c0af906bcaf704e4af506b8af306b58920050e3b0514eba020d29b035131a01b469b00a0f7a072c237070e0d306d0b0200a4fd30730000161d6fa,
0x41e216200020001ea3001001b1a7c0531a7403b1a6403a4f6801108c80001a5c00c1a8c02508e400408d401e62480143ae8083047000504840094c6806d1618002046c00d1a6c0283de81cb08dc1c3834c1b42c080293f4c1cc047c089000058800081291a8801250ec0b93b081494c880702bdc13962480143ae80834c6806d2bfc1a4604801338e80b55be8004047000504840091618002046c00d1a6c0283f681cd,
0x533b02192c3010529a008ceda0058e620028e3b004d8b2009183a0065813007423400002330045453007d3db006c6a30094697003069f0021ea3001058800081200014b0200a4ff206f8f53052c237070cf7a072c69b00a20d306d000008e0daa1a70698002400008d400808cc01150c80344f6c05308dc1c33f4c1cc3de81cb00002381a7c00803145880009fbb01809e8001400004800050178588000800027a0005,
0x469c0024699002c6a30095ea3001058800081200014b0200a4ff206f8f53052c237070cf7a072e0d306d000008e0daa0000001370c0d9352c04f34880d54cec0864b0c0414a680233b68016398800a38ec01362c802460e8019604c01d08d000008cc011514c0a34f6c03a1a8c0257a8c004162000204800052c080293fc81be3d4c14b08dc1c33de81cb834c1b4000023836a8699002c001370c0d9352c04f34880d5,
0x40394ec80010000695000c0384ec8001000069300080ca048000508e000000006a300000103d4c14b08e000000013b2000401c1a741841a6414d626c0033b0c0494c8809d36a80001a7c0081a5c00c1a8c0251a6c0282c0802904800051620002834c1b400002380000001370c0d9352c04f34880d54cec0864b0c0414a680233b68016398800a38ec01362c802460e8019604c01d08d000008cc011514c0a44f6c03b,
0x40071a941c71a5c0041a6c0281a640051a740081a7c0011a8c0001a840061a4c0021a54003000000001193b200040001a7c00100cd3b200040001a7400800c93b200040001a6400501493b200040001a5c004]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w4_u : ¬ FormulaSat w4_f :=
  checkW_sound w4_f (unpack 10 w4_k) 14 w4_p (by decide +kernel)

theorem w4 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282061496371899861069412663364157440) t → 4 ≤ t :=
  lf 340282061496371899861069412663364157440 3 w4_r (by decide +kernel) w4_u

theorem w3 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282061496371899862154763612166553600) t → 5 ≤ t :=
  e1 (T' := 340282061496371899861069412663364157440) (k := 4) 5 false 4 0 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) w4

def w6_r : List ℕ := [0, 4, 16, 20, 32, 36, 48]

def w6_f : List (List ℕ) := enc2 7 3 (fun r => (340282061491710353032365901738530570240 : ℕ).testBit r) w6_r

def w6_k : List Nat := [
0x2fd6424922909f1a8a60000000000063cf4a4000000000fc633edf4007c800000028800005047a391a0000231f13c004ee74007ba2d8ac44530d840060a24d2c01d9a0ce00003d97e000000000007a80000f4442f97a00003cc0087002190af2040281a02038140203,
0x2000000000700026c650682802080081c080000378c60200004000000000000000000a000000000000ff000000000a0001fc1c0a04c361a0c86000000026a7e0037355a8d300000000069265a2986833c00006725d2ccd6632d94c9002540094369b12600359500000,
0x200000000000199040040398fc7c00a98013800000000000a9162a3500053e9c00a6888af4c2b52e9400000007a000000000000000000003900000008952401480051e8c0088802202987800010e86c321600388021455a280213440050e84000050479080041c0000,
0x20000000001000000000000000000000000000b0000000000000000000000000438c8dc0000158d85435001d2aaa28c08d431750368009f6c8002a0000000000000279b05d2e458b6002d164009d6bd5000428a8022913003580000000000034000000000000000000,
0x35e0000148782f0008a77005740000223700000ae001b600001d94600000000000ad9d40000000000000000580000ad000011d8e46e340000078000000002b2000000000000e8000000005600000000000000000b000000055c000000000000008800000000002ac00,
0x20000002ca000011dc600002b8f200000015aac7100156e1000b80164072a800000018c000012aa5c0005429c00200037c48a6000024a0052800001f31000000000186c60000000000092002c4001698000009191ac3600037800dd004880121900023e5f8f000015f,
0x376000000000000000175000000174b98000172b8dc2df6eb6800016cb5800016a93da6d1675880000270000000b03313400002600000003e1ec00e5000004c4b93000004a00000ca00000015e1700124000010921c800000000000000e0c87a00000000fb30001800,
0x2eb97cbb252d96645d590c7e3a578dc63a400000000000000000000000000000b7c5e296c005aad00189c461f0d8559ca9d1299400000000039c00000000001845960c247e73608fb81c05fc0000bf5f6f97b00002f404030240000bcde00177000000000000000000,
0x24e1d0e400000000000000000346000000000000000000000000265a2d0e833f9ecee733600000000000000000000cd664000000000019800000000000000000000000000000000000000000000000000000000000000017a11728341205007fcbe59719598e532730,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e6eed000000000006926d359a4cc00ec5e2ed7430,
0x2000000000000000000000000000000000000000000000000000000000000000007700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001399c0000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069ddfa6d28000000000000000000000000000000000,
0x5e200000000000000000000000000000000000000000000000]

def w6_p : List Nat := [
0x40003e4c16b05c9a5405880003de816a05b1a5405880003dcc16905a9a5405880003d6c1680499a5405880003d4c12606020d305680002c1416705fe0d305680001a9416605fa0d3056800008dc16505de0d305680006950162059da500598d220569a5305a000605e0e3a0589a550499ea201f011e05e4f520595fba060423605f5a4705a5a4305b5a4b05ada4505b9a4905bda4d05c1a4f05c5a5705cc000834c15a,
0x4f9a05b0f7305a60d305680007eed873046400c1a740131a641351a5c1341a4c1321a541331a6c1a34ec800e08e000408d402508cc0ae1a7c199614815760ec1562bf00f11a8c0b12c0c1831a840112c041827a8807c2bcc1192bd411a2bdc11b2be411c2bfc1591a941663d4c12608dc1653e4c16b3de816a834c15a2c141670001fbb61ccafa055817669501620000fb2058817569501620000f9a05b01746950162,
0x46a50598fb20588f9305acf7305a4f5b05a02370594f5304980007eec07c003069f006c69d004c69b0048699006869700646950060693005c6a302c46a10045ea201f06a505980007eed3b3046800c1a6c0121a641351a5c1341a4c1321a541334ec800e08e000408cc07b08d40201a7c1981a74197616c15860c81552be81562be411c2bdc11b2bd411a2bcc1191a8c0b11a840117a8807c1a941663d4c12608dc165,
0x573a0051723016c9e4001c58903949e901f49db00d09dd00a49df00d49e100a89e700d858b046411f02c5fbb01f09eb04680003968e7a398dea35d6c9e2046c17c7eec07c00009eb046817b7eec07c000058b046417a7eec07c000011f02c400c1a7c10e1a6410d1a5410b1a4c10a1a741061a6c0ff1a5c0fe50480264fcc04a4f4c0474eec06308d000408e400e4ecc11a08cc0af61cc1191a840111a8c0b17a8807c,
0x40ea5c68041162c119047c0b17eec07c0000e5a39e858804689de278c11c0004583033058100bc57d00e457b00e12da00b457f0134120000011b02a811d008c58702dc58503a9743008971a01049e2046c9e100a89df00d49dd00a49db00d0589039458b046411f02c5fbb01f00003968e7a3a0ce637a8d75b046c0011614091160402f15f403915ec0384ae801f160c0b915fc04d0480000047400d046c0a7161c195,
0x411a278858305540000474024048402f4b0c092047c0b10000e6304689e05c8858104d40000474061048404d4a88051047c0b10000e4204689de15fc134000011d009012100e52c301a811f02c4000398c11a277172215f4133000011d009012100e12c3014c11f02c4000398c11a276972215ec1320004583033058100bc57d00e457b00e12da00b457f0134120000011d008c9e104509dd044c9db044858702dc585,
0x572301609da04c8583055411f02c458b0465fbb01f000038e8e5a398c58827a011a27789e4278857e27809dc04c806004801964a6c0c516180011614156160413515f413315ec1325c8c05c27980077eec07c162c11927ac11a0000e3a398c58827a011a27789e4278857e16089e027709da04c8000047402404840ba4b0c06c047c0b10000e6304689e45c88585055800004740a504840b94ae8090047c0b10000e5a,
0x411c2794117277c1167eec07c162c1190000e3a3908e5a39e8e6316209e8046974204f00000474024048401f4b0c06a4aec06915f000115ec157161c1931614191160418c5c8c059047c0b1162c1197eec07c0000e5a398c588046857e16089dd05600000474024048401f4b0c0534aec052047c0b10000e5a398c11a5c8857b055c0000474024048401f4b0c0534aec05215e800115f4133161c192160418b161412c,
0x49e901f4589039458b046411f02c400038e8e423968e7a3a6ce83398dea303941322794014277c03315fc0515cec00d5c0c01e4a8c061277409f27840a0278c0225d0813c0000e3a3908e5a39e8e6316209e8046811d04c80000474046048402f4bec06d046c0ad047c0b10000e9b5d689e01604159029012006352a304f0580000457b055c57d04cc587065058504b972301689e004c89dd0560583055457f04d09e3,
0x48c623288cc578c11104448ce00255e201d08c9061c8c506148c3061118303c88d1000c0007a88d2300148c623288cc11b413c001846d03d446f03d846b0310469030c4670224465030846303051a2056d1c2057800011c0d43358c003046c001161c0bb161409115fc0ca15f403915ec0384ae801f4b6802d048000004741321604159160c155279c0a1278c02227840a0277409f276c0d95d0813c046c0ad5d6c11b,
0x40844608074578c11111b413c2334040232c056231c05511ac068119c03a590c05f582c07746ac05d0010002000c11b360c04200240ec27a00eb35880cd352c09435080fc34880fb16200011614091161c096160c0cc16040cb15fc0ca15f40c915ec0c84b0c0624a680604ae801f4b6802d001c00811c40052344003162c1190000e3a3968e7a398dea25d681210330009233c11123241472314146230c14500008d0,
0x446611a88c6232964204f000727a402e279c0832784081277407f276c07e1620001161c099160406d15f40d315ec0d227940141614095278c041160c090277c03315fc0514be80465cec00d4b6c0a95c6c0234aec0a55c0c01e4a8c061047000004840cc046c0ad27ac11a7eec07c162c119047c0b10000e3a3908e5a39e8e9b398dea25d680cc00248cf02d88c902d48c502d08c302cc46e001846902184650214463,
0x48c7015446b01a046700e960b01dd1ab01740040008003046cd4b0250d2203ecd4203f0d62033400903b12c3018929a01812ba007d2da00b412000b8d8204609e8001c9e502e09e30208007002047100148d1000c9db00d09dd00a49df00d49e100a89e700d9fbb01f09eb046800038e8e5a39e8e637a8975b16240f2001846f0140469013c4650234463023046d04f11e200b08cd010047100140007a88d83348c005,
0x41190000e9b3a0ce63162011b0348001160406d15f40d315ec0d24be80780468000048401f4aec0fb161c0c516140fa160c0f915fc0f8162c119047c0b10000e5a3a6c588047129b0314001160408f15f406915ec05215fc0f8160c0f916140fa161c0c5162c11900005884a6d2bb03ec00611b40f211a40861194085118c084460807411bc18a578c1482330009233c032232403f231403e230c03d590813c232c056,
0x5643034cd43027171b008cd63027973b00340003968e7a11c08d004749e9360c005034c06004800004a6c0c5047c0b10000e3a3968e9b162011a04700c500248cd015c8cb00f16230179603010cd630278d43027173b003571b008c8c300f48c500f88c701c88c900fc8cf00c80003968e7a23409e9001564304740d3000458501b05830260587026458101b457f035057d034c57b03492c202992e203812fa01e058b,
0x447100148d1000d71b008d73b00340003968e7a7a8975b04757025c8c9e9034c09316180014b0802415ec157160413515f4133162c1190000e5a398c9dc2780588046857e160811d161172203e000611ac0c4119c08911b40f511bc0f411a40f311940bd118c0bc470811f468815c46280da000047034a8d42358800903d400611b408a11ac0be11bc05011a404f119c08e119408d118c08c470c11d468c0db478802c,
0x40f816140954b6c0a95c0c01e04700c5160c15515fc134278c11c046c0d216240f2278402a277c03527740295d680cc7a8c0e50000e423968e7a3a6ce8338e8e6303140b211a8006232800911b4088233402146a8076582804435280d711bc05011a404f119c08e119408d118c08c233c032232403f231c072231403e230c03d47880455908122000800200240f500140d3358c09e350c09c34ac0d53608118001c008,
0x42330059413042d3fb05093db0408f7a05a8f9a05b0fb20588f9305acf7305a4f5b05a0f530498237059400008e0b031a540d30314e6200ace820074e9a0054e7b0070e5b0040e43003ce3b002983a019185a012d87200998530095833008181b00dd813002c2340010233005941304293fb05053db0404f7a05a8f9a05b0fb20588f9305acf7305a4f5b05a0f530498237059400008e0b031a4c0cc04c89e9034d722,
0x585a012d87200998530095833008181b00dd813002c2340010233005941304353fb050d3db040cf7a05a8f9a05b0fb20588f9305acf7305a4f5b05a0f530498237059400008e0b031a640f900102330194235018d41304313ba03f82370594fb20588f5b05a000008e069703940c5398802b3a0801d3a6801539ec01c396c010390c00f38ec00a60e8064616804b61c8026614c02560cc020606c037604c00b08d0004,
0x402560cc020606c037604c00b08d000408cc016504c10e4fec1444f6c1053de816a3e6816c3ec81623e4c16b3dcc1693d6c1683d4c12608dc16500002382c0c69f03f800408d404a08cc0164fc81064f6c10408dc1653e4c16b3de816a00002381a740fc001023301e8235011d3fb04213d203fc2370594f9a05b0f7305a400008e069b03e80c5398802b3a0801d3a6801539ec01c396c010390c00f38ec00a60e8064,
0x4e7a398ce8327a0106000011d03fc121041811f02c400038e8e423968e7a398c9e804680ff03ec58903ad29a01812ba007c00038e8e5a27a01210418007279c0832784081277407f276c07e2794014278c041277c03316201325cec00d5c6c0235c0c01e27ac11a7eec07c0000e3a3908e5a39e8e6327a011a04740ff0314e6200ace820074e9a0054e7b0070e5b0040e43003ce3b002983a019185a012d8720099853,
0x401060cc020358c03b4fcc04a39ec01c614c025352c09a398802b60e8064162c119047c0b13ec81623de816a3e4c16b3dcc1693d6c1683d4c1260000b031a842354f68e8303c8001162408015fc0e82778007161c093161406c160c09816040d015f40cf15ec0ce279405b279c0a1278c02227840a0277409f276c0d94b080a64b880e05c880a75d080aa04680ff0484106162c1197eec07c27ac11a0000e3a3908e5a,
0x4e423968e7a0480e633a08d6b04680cd03ec589033529a01812ba007d2da00b400038e8e5a3588e7a048406002ec58600041200000583055457f04d057b055c585055858104d457d04cc11b029c9e500509e3010458903c811d03889e700d89e100a89df00d49dd00a5723035d73b036171b035975a01089e80418d8200a141200998730054e9b0315ea30044e3b0029813002ce43003d81b00dcd4300c13d3011ce5b,
0x411a3e6816c3de816a3d4c1263dcc1693e4c16b3d6c1680000b031a842354f68064001846702384650234463023000011c046811a846c11b91e302300011624080160c0e915fc0e815ec05315f406a1604092161406c161c093162c1197eec07c00001204b0c9df0418007278c041277c0335c6c0235c0c01e27ac11a0000e4239689da27709e027909e627a011d03fc0735d0c0ab27a00ff0470000047c0b10000e3a,
0x49e2001c9df0418587024c58501b0581024857d01a857b014c9e9035c9e701709e5016c9e101689dd01649db01612c20299722029c11a0334d6a01513fa012d85b0074e8303c8e6200ad83a0190d4b026800700208d1000ce43003d81b00dc00903d4d4300c13d3011cd2b009d3bb018c4710015ea300441210180e7b00718530094d6300ed3f30128e5b00418330080e3b0029813002cfb2058858b0465fbb01f09eb,
0x5ea300441210180e7b00718530094d6300ed3f30128e5b00418330080e3b0029813002cfb20589fbb01f0f530498f7305a4f9305acf5b05a00002c0c6a108d49e8162057f01b0009233c032232403f231403e230c03d2334057232c03c231c071590802c588c05e580c04357ac0750010002000c045478c08c3608028504802661cc0153a6c07811bc0f011b40ef11ac0ee11a40ed4bec0d415f8001160c12b1624082,
0x55eb01d40040008003011400700208d1000c00903d447100140007a88d2a3508d62360d1e20234009233c032232403f231403e230c03d2334057232c03c231c071590802c588c05e580c04357ac0750010002000c0453608028504802661cc0153a6c078478c08c046813411bc0f011b40ef11ac0ee11a40ed277c0e84bec0d4001c0082344003390c00f606c03700240f5350c0304f4c04734ac0274eec06311c4005,
0x404f478808d11b40a700240f511c4005001c0080001ea234a8d423588d4b360c08d0008005047400301d91c202291ab02200000018d620020d4b11b40a700248cd00848cf00c960a011164204880020008005036c8cb02c88c904a48c7039c8c504a08c3049d1a202f800700208d1000c0007a88d420020d4b360c46b024c009233c032232403f231403e230c03d2334057232c03c231c071590802c588c05e580c043,
0x45830260581034174202a975a02b52fa01e12e20381fbb01f09eb046858b04640000480e9b27a058815f857a15f0e83277811b01e00061194067118c06646a80a3582c0cd232c03c231c071119c0872334040580c04357ac075462c0a2590c05f11c400523440030001ea234a8d42352c46c360846e11a846800140d400248cf05308c9052c8c505288c3052400023408cc23188ca582c0cd023046f014046b024c469,
0x458b046400039e81203a6c9e8162057e15e8e5a15f0e8301e0007279c036278402a2774029276c0345d680464bec06d27940141614095160c1555cec00d4b6c0a9278c11c0470000046c07827ac11a047c0b10000e5a39e81203a6c9e8162057e15e857c3a0c9de01e0001161c099160406d162c119000058815f857a15f058216112fb01b412f27900071610001278c022279c036278402a2774029276c034161c099,
0x560a0110002000800503508d1000c1210180e7b00718530094e5b00418330080e3b0029813002c46d029c00903d447100140070020e9a0055872009941300a0d830234d4a00c53da0190d6300ed3f30128d4300c13d3011cd2b009d3bb018dea3004457f01b0f9a05b0fb20588f5b05a0f7305a4f9305acf5304980002c0c6a108d49e8162046e11a846801b0001161c130161412d160c0e9160412a27780787eec07c,
0x406c03348cb02c88c7039c8d1000c8cd00840007a88008582c46b02640be11a80d4468c0db0001ea234a8d42352c46c360846811b800501d40cd232c03c231c071233404058280a3580c04357ac075590c05f0010002000c076001c00823440030001ea234a8d420020d4b36091aa01c40783a0801d616804b4fec05435ac12158ac09b23280cd15f413815ec137231c0e611980061194067118c066233402146a8076,
0x40a735280314f68064048406000240f539ec01c358c03b396c010350c030390c00f34ac02738ec00a614c0254fcc04a60cc0204f4c047606c0374eec063604c00b001c00811c400523440037a8c011047c0b13e6816c3ec81623e4c16b3dcc1693d6c1683d4c1260000b031a842350094007279c08327940b8278c0822784081277c080277407f276c07e162006c7eec07c27ac11a00006a108d446a11a0b0311b89e8,
0x574201cd73b036058b0464000352ce6335ace83360ce9b34acd6239089e900dc0d20468000162402e047c0b17eec07c0000e633a0ce9b27a411c0480026000011d02a011b02a9722027574305509e801b0e630314e82007585a012d3fb0150d6b048562b026c8ca03348c70398466001846b02648cd008560a0110002000800501d446f030046902fc465019c46301991aa01c4e9a0055872009941300a0d83023446d,
0x40a515fc0514a8c0610470000048401f047c0b10000e633a6ce4239689e8162011a15e857c161004700045830318587031c5850244581023c57f04f457d01a457b014858903ad2a202912ba007c58b04640003908e5a27a0121007c001162409415fc04d160c0b9160402f15f403915ec03816140ba161c0bb4b0c0620480026047401e277c035279c0a1278c02227840a0277409f276c0d927940145c080d55d68042,
0x401f7eec07c27ac11a0000e633a0ce9b119ce427a88e5a27a001f01709e6001d72205589e504bc9e104b89db04b0584011c9dd05609e3010458302409df00cc57f014571b008d2bb029570300792a3018411c000057d04e057b04dc11b0348121007c9eb0469fbb01f011f02c40007a88e633a0ce9b119ce4239689e8162001f016c9e403fd72203e09e700d89e100a89db00d175a01192fb01b49dd056058302412bb,
0x48ca033400301148c703991c3022518a021d1e30230466001846f030046d022046902fc465019c4630198007002047100148d1000dea30044d4a00c53da0058e6200ad83a02b8d6a01513fa01e8e82007585a01ecd8200a14120194e9a005587202bc8cd0084f7305a4f5b05a0fb20588f9a05b0f7a05a80002c0c6a108cc00811a960b46ac01f001c9e7020c9e502e09e302089e102049df02009dd01fc9db01f8588,
0x51e3013d1cb04ec8cd00840002340d6b360d60b0014469010407223180cd590802c232c189478c050234400323340210001ea2360d60b001446f00f0006119413a118c13947280dd58ac09b23280cd231c072590802c478c08c233402100004702340d6b360c46a582c466001446c11a046e00dc01f27a4037396c010390c00f60cc0e3606c0794f480304ee8027358c11e350804334a80a2588c150580803c0010002,
0x4e8304689e05d0858100f0007279c08327940b8278c0822784081277c080277407f276c07e27ac11a7eec07c00009e8162402103348cb06208c7061846c00dc469010446f00f0004000800301d846700e91ab007c8cd0084007002047100148d1000dea30044d4a00c53da0058d6a01513fa01e8d8200a14120194fb20588f9a05b0f7a05a80002c0c6a108cc00811a960b007c0cd231c072232c09b590802c58a80dd,
0x457a15f057e27805841608121010c02d4b6c0ca048000015f8001047401e161c130161412d160c0e9160412a5c08033047c0b1162c1197eec07c0000e4239e8588046857a15f09df01040a4048012b4a8c0c61608001160403c161c0b716140ea5d0c022278800715fc13416240217eec07c162c11927ac11a0000e8339089e8046857a15f09e027709e627909da277803c000011d02b012100bd2e3034011f02c4000,
0x404a00f09e702849e5005174202b173b003411c000012102909dd063c9db06392e302612a303189df0104589008411f02c5fbb01f00003a0ce4239e89e8046857a15f09e0160c03c00f09e700d89dd00a49db00d09e5005175a011973b003411c0000121010d2fb01b457f04d09df0104589008411f02c40003a0ce9b3908e7a27a011a15e857c278058416080470004587025858100bd2da00b458b046400039e8588,
0x4235008058702dd722045583200409e2001ce5a03fc23301ec9e700d89dd00a49db00d185b007575a0118e83011c9df00cd70300792fb01b457f01452a301849e5005173b00346a50598fb20588f9a05b0f9305acf7a05a8f7305a4f530498237059458b0465fbb01f09eb046800016209e02c0c57c15e8584160811a04749e83908e7a3a6c0200000121059011d02a52fa04f92da025411f02c40003a6ce7a0468585,
0x400611a40861194085118c0844608074578c11111b408b232c056231c055119c03a2334040472c0dc582c07746ac05d590c05f0010002000c11b11ac1a6234400311c4005001c008360c10f35ac1093588107352c09a350810000241367a8c01134880fd1a8000c1a8c06f1a7c01b1a740131a6c0121a6401a1a5c0191a540181a4c017504c0b04fec04c4fc80e44f6c0494f480484ec800e08e0004160000139880a8,
0x419a1a881a22c14167834c15a7eec07c0000b0200d000c1a7c0fe1a640f91a540d31a4c0cc1a8c1311a740fc1a6c0fa1a5c0e508e400e4ecc02f1a94166834c15a3d4c1260000e3a2c0c6a000bc00c1a8c13f1a7c01b1a740131a6c0121a6401a1a5c0191a540181a4c0171a941660000e3a1a813b300bc000046c0a6048402f4b0c092047c0b100009e0398c11c160402900248cf02d88c902d48c502d08c302cc46e,
0x4b0200d0f5b05a000027a46a1047423334ac047001846502f446302f118a0368008000800500dc007002000301151e3023047100140007a88d4b35acd8311a046a11b046e34a846600dc0a3582c037234400346ac03611c40050001ea2352cd6b360c46811a846c11b846600140370018465019c463019800011c046811a846c11b846646ac03603c4b010684aff0680afd067cafb0678af90674af70670af5066caf3,
0x400d614c1255ce809e4fc803b358808d350c02334ac0473608028352803150480654f680162c080343e4c16b3ec81623de816a0001ea227a46a10474233008c010396802360cc0e35c6809c4f480302c080343dcc16900009e91a8411d08ccd43008c03611bc0c011b408811a40bf46a80a3582c01f35280314f680162c080343de816a00004701a842330014466002046a00d800f390801e606c0795c080d54ee8027,
0x48c902d48c502d08c302cc46e001846902184650214463021118201d15e3044446d022c8cb01588c7015446b01a046700e88cd01011cb037160b01dd1ab0175643017c0040008003046cd83043cd6b0424d62041cd4b0268d420400d2203f400904d941302c13fb01313f203913db01253d201213b20038007002047100148d1000cfb20588f9a05b0f9305acf7a05a8f7305a4f5304980007a886a108e40470070e7a,
0x53da005a0d30568b0200d06a50598f7a05a8fb20588f9a05b00001a80233012c001161c0bb1604029278405a15f403915ec03816140ba160c06b279405b2774059276c058279c05c4b0c0625c8809d04800263a680153a0801d398802b3528031047402361c80af616807b60e80ae4f6801608c800408e404708d4025162c1192c080343ec81623e6816c3de816a08dc1650001ea216209e915f86a100a4009233c0b6,
0x41234ae8124046800004740a85c8809d162402e396806e4f48048398c06f4f6c049048404e1a8800c1a7c01b1a540181a5c0191a6401a1a6c0121a4c0171a740134ec800e08e000408cc04b08d400b604800a38e802f047c0b17eec07c3d4c1262c0803408dc1651a941663de816a3dcc16900006a0352c9e901441311a8800c1a5c10c1a6c10808e40491a7c1051a741041a641031a541021a4c10150480654fe807a,
0x4119047c0b13d4c1262c0803408dc1651a941663e6816c3de816a3dcc16900006a027a0061001c9e7054c9e104509dd044c9db04489eb046800027a09e227789e45c6c06103ed29a048d2ba0490e5a01b86a2003069f006c69500606970064699006869b0048693005c69d004d3b200393d201202380010233012c235002d8120028e3a00bcf7305a4f530498b0200d023705946a505980001a80588046c06003ed29a,
0x4166047c0b17eec07c3e6816c00006a04aec0520004587031c581023c57d01a457b01492ba037971b01849e5045c9df04589e3045458301ac585034457f025d74302ad72302a12c3037d2e3038411c000011b01805890084e5a01b93d20120e6301bd3db0124e8301c13fb013012101386a2003069f006c69500606970064699006869b0048693005c69d004d3b200382380010233012c235002d8120028e3a00bc58b,
0x40b623240b523140b4230c0b323440030001ea200208cc23188ca11bc0630004587031c581023c57d01a457b014857f025c58503452e30384e8301c13fb013058301ad2c3037c11c000011b018058900b89e801841210138e6301bc6a2003069f006c69500606970064699006869b0048693005c69d004d3b200393db01242380010233012c235002d8120028e3a00bc58b0464f7a05a8f530498b0200d023705946a5,
0x402e048404e1a8800c1a7c01b1a540181a5c0191a6401a1a6c0121a4c0171a740134ec800e08e000408cc04b08d400b604800a38e802f11c40057a8c07d27a00613d4c1262c0803408dc1651a94166047c0b17eec07c3dcc1693ec81623e6816c00006a0358c46a002004000248cf05448c9053c8c505388c3053400023408cc23188ca588c06600184650308463030400011c046a119846c11b8468470c06400248cf,
0x58120028e3a00bc9e80184fb20588f530498b0200d023705946a5059811f02c5fbb01f00001a80d6311a80400190469030d1c20479623019846f018c46d022c8cb01588c7015446700e88cd01011cb037160b01dd1ab0175643017c0040008d4b014400700208d1000cd6b01cd74302ace8301c13fb0130d83010975b0388e9b044141302c0003046cd42035971a03792bb0148e5a01b93d2012011c000011b0180589,
0x469d004d3b200382380010233012c235002d8120028e3a00bc9e80184f530498b0200d023705946a5059811f02c5fbb01f0f7305a4f9a05b00001a80d63010008c11bc05011a404f11b408a4788161470c120002004011c40057a8c07d360c0425d6c0e20470000046c060162402e048404e3a6c1101a8800c1a7c01b1a540181a5c0191a6401a1a6c0121a4c0171a740134ec800e504c0b008e000408cc04b08d400b,
0x400408cc04b08d400b604800a38e802f162c119047c0b17eec07c1a941663e6816c3e4c16b3de816a3d4c12608dc1652c0803400006a00028002002415f001405d472c0f746a806811a8040000c11b352c051001c00811c40057a8c07d35ac0735d0c0ab3a0c0704fec04c35080d65c680de4aec052396806e4f480480470000046c060162402e048404e1a8800c1a7c01b1a540181a5c0191a6401a1a6c0121a4c017,
0x5ea3002c000001c008011dea3002c6a0002800008e400e0094b0200d06a0002800008d400c00446a000280007a8c00b000457d032457b03205870258581032d2da058d73b0360d63010058301ac585034457f025d2c3037d2e3038411c000011b018058900b89e80184e7a05001210138e8301c0e6301bc6a2003069f006c69d004c69b0048699006869700646950060693005d3fb01313f203913db01253b20038238,
0x400a4fe80110000d6a004402b2c0803460e800e0000e6200380311a8000a4f6800c0000d4a00300af3ec816208c8004000187200580653ec816208c80040001412004c07b3e6816c08c8004000185a004807a3e6816c08c800400013fa00440ae3de816a08c8004000183a00380163de816a08c800400013da003000408d400c08dc16508e400e000023200100037a8c00b00008d1000c0057a8c00b00004710014008,
0x4055582c01f11ac0162c08034352800c001c00811c40051a8000a08c8004360801323440030000d62002000300248cf05488cd015d62a037562301780040008003011160b02648cb02c88c904a48c7039c8c504a08c3049d1cb03dc8d1000cd6a00440070020d4a0031ea3002c000358800811ac0160054b0200d187200580003a6801500a06a00029412004c00036080130074b0200d185a00480003a0801201506a0,
0x4d82004c232001000000249e9005801c2c08034614c0090000e7b002412508c80043e4c16b4fc80090001853002403b1a8000a358800300013f2002400900200030000d62000c00611b408b11bc0f611ac0c411a40c3119c08911940c2118c0c1472c160470811f35a801111c40050000d62002400900248cf00c88c900fc8c500f88c300f564200b11e302388cd015c46600d96230178004000800301108cb01588c7,
0x575b00a92fb01b49e00080585012811c0000121000411b03485890084e9a0054e7b0024b0200d0e820048e62003811f02c400027a0e4215f857c15e8582005c001161c09616040cb15f40c915ec0c8160c06b4b6802d4b0c062161404a046c0d2162c11939ec009398800e3a680153a08012000058815f8121000402915fc04d16240ec277c03504800265d6804204740231a8000a7a8c00b3a680153a08012398800e,
0x5703007973b003411c0000121000411b034858900849eb0468e820048e620038e7b002411f02c4e9a005400027a0e4215f8000001c9e300889e701709e101689dd01649db016174202b172200912e303392c3014c9e5005173b00349eb0468e820048e620038e7b002400027a011d277857b006003c27841901608017046c0d2162402139ec0093a080127eec07c3a68015398800e00009e8390857e15f057a005c046,
0x518a0368d2b009d3bb01e581a003ce4200009e9005846b01a046700e846d02291ab05751c3048047100146a00028f5b05a02320010b0200d0d4a0030d62000c0000024003010457d033c57b03389de04d12e2025c57e000011b03485890084e7b0024e9a0054e820048e62003800027a0e420000007278c022279c05c278405a2774059276c0585d080ac5c880244b8c0cf4b0c06a15f001715ec018277c0332794014,
0x4087462c0a211980360010002000c044582c01f002400308c80041a8000a11c4005001c008352800c2c080340000d2a11a80020288004000918a021c003011446600dd1e3023046f03c046d03bc46b03b846903b45890084d2b009d3bb01e581a003ce420000009000c0070020d82004cd6a0044d4a0031ea3002c47100146a000282320010f5b05a0b0200d000027a057f001800611bc0f411a40f311940bd118c0bc,
0x40000108d82004c9e800000005d6800401ccd6a00449e800000005d080030274d4a00309e800000005c88002008dea3002c23200106a000289e8000000004740010041833038ce5a01e13d200c057d069457b0690d42024c46a0008121000457f0018d2b009d3bb01e581a003ce4200005890084b0200d0f7305a42320010e820048e7b0024e9a00546a00029ea3002cd4a0030d82004c009000cf5b05a000027a0000,
0x4004000057f00100b90480000278c0030000583000c0ba048000027940020000585000803904800002774005000057d00140380480000276c001000057b0004062398800e048000000012c3001c0355d6800400009df00100225d0800300009e3000c05b5c8800200009e5000805a5c8800200009e100180595c8800200009dd00140585c8800200009db0004026398800e3a080123a6801527a000004740010000120,
0x404315fc004162400715ec001048000039ec00927840061614002160c00315f400500000000250d4a00312c3001c0001624007013412000009df]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w6_u : ¬ FormulaSat w6_f :=
  checkW_sound w6_f (unpack 9 w6_k) 14 w6_p (by decide +kernel)

theorem w6 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282061491710353032365901738530570240) t → 4 ≤ t :=
  lf 340282061491710353032365901738530570240 3 w6_r (by decide +kernel) w6_u

theorem w5 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938463463374590874416578560) t → 5 ≤ t :=
  e1 (T' := 340282061491710353032365901738530570240) (k := 4) 6 false 0 0 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) w6

theorem w2 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282265112749608929634648453666570240) t → 7 ≤ t :=
  e2 (T0 := 340282061496371899862154763612166553600) (T1 := 340282366920938463463374590874416578560) (k := 5) 0 64 0 20 0 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w3 w5

theorem w1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366524797650799819199030823546880) t → 8 ≤ t :=
  e1 (T' := 340282265112749608929634648453666570240) (k := 7) 3 false 4 0 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) w2

theorem w0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366841710300930663525751579278336) t → 9 ≤ t :=
  e1 (T' := 340282366524797650799819199030823546880) (k := 8) 1 false 8 0 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) w1

def cw : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩

end PEqualNP.Outside.V_meta_106937__k9

theorem PEqualNP.Outside.V_meta_106937__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300930663525751579278336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300930663525751579278336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_106937__k9.cw, by simp [PEqualNP.Outside.V_meta_106937__k9.cw, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩,
    PEqualNP.Outside.V_meta_106937__k9.w0⟩
