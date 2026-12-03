(* ========================================================================= *)
(* Complexes as sets of simplices, and the homology of a simplex            *)
(* (blueprint: Definitions "Vertex complexes", "The chains of a vertex      *)
(* complex", Lemmas "Chains of complexes", "The simplicial homology of a    *)
(* simplex").                                                                *)
(* ========================================================================= *)

needs "proof/finite.ml";;

type_invention_error := true;;
prioritize_int ();;

(* a vertex list: nonempty, nonnegative, strictly increasing *)
let vertex_list = new_definition
  `vertex_list l <=> ~(l = []) /\ ALL (\v. &0 <= v) l
    /\ PAIRWISE (<) l`;;

(* l is a subsequence of m *)
let subsequence = new_definition
  `subsequence (l:int list) m <=>
     ?p. PAIRWISE (<) p /\ ALL (\i. i < LENGTH m) p /\
         l = MAP (\i. EL i m) p`;;

(* a vertex complex: a finite set of vertex lists closed under nonempty
   subsequences *)
let vertex_complex = new_definition
  `vertex_complex K <=>
     FINITE K /\ (!l. l IN K ==> vertex_list l) /\
     (!l m. m IN K /\ ~(l = []) /\ subsequence l m ==> l IN K)`;;

(* the vertex complex of a list of facets *)
let facet_simplices = new_definition
  `facet_simplices fs =
     {l | vertex_list l /\ ?f. MEM f fs /\ subsequence l f}`;;

(* the faces of a vertex list: its nonempty subsequences *)
let simplex_faces = new_definition
  `simplex_faces l = {m | ~(m = []) /\ subsequence m l}`;;

(* the generators of degree n of the chains of a vertex complex *)
let vertex_generators = new_definition
  `vertex_generators K n =
     {Gmsm (Vertices l) | l IN K /\ &(LENGTH l) = n + &1}`;;

(* the vertices of a generator Gmsm (Vertices l) *)
let generator_vertices = new_definition
  `generator_vertices g = @l. g = Gmsm (Vertices l)`;;

(* the boundary of an n-simplex: sum (-1)^i d_i l *)
let vertex_boundary = new_definition
  `vertex_boundary n l =
     if n < &1 then frag_0
     else ITLIST (\i c. frag_add
                          (frag_cmul (sign_power i)
                             (frag_of (Gmsm (Vertices
                               (vertices_face i l)))))
                          c)
                 (list_init (n + &1) (\i. i)) frag_0`;;

(* the group complex of the chains of a vertex complex *)
let vertex_chains = new_definition
  `vertex_chains K =
     (\n. free_abelian_group (vertex_generators K n)),
     (\n. frag_extend (\g. vertex_boundary n (generator_vertices g)))`;;

let GENERATOR_VERTICES = prove
 (`!l. generator_vertices (Gmsm (Vertices l)) = l`,
  REWRITE_TAC[generator_vertices; injectivity "generator";
              injectivity "simplex"] THEN
  MESON_TAC[]);;

(* the elements of a strictly increasing list are increasing with the
   position *)
let VCX_PAIRWISE_EL = prove
 (`!m:int list i j. PAIRWISE (<) m /\ i < j /\ j < LENGTH m
                    ==> EL i m < EL j m`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
  INDUCT_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT_REFL; LT_SUC; CONJUNCT1 LT; EL; HD; TL; LT_0] THEN
  ASM_MESON_TAC[MEM_EL]);;

(* a strictly increasing list is determined by its set of elements *)
let VCX_PAIRWISE_SET_OF_LIST_INJ = prove
 (`!l m:int list. PAIRWISE (<) l /\ PAIRWISE (<) m /\
                  set_of_list l = set_of_list m
                  ==> l = m`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[set_of_list; NOT_INSERT_EMPTY; GSYM NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[PAIRWISE; GSYM ALL_MEM; CONS_11] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `h:int = h'` SUBST_ALL_TAC THENL
   [MP_TAC(SPEC `h':int` (ASSUME `!x:int. MEM x t ==> h < x`)) THEN
    MP_TAC(SPEC `h:int` (ASSUME `!x:int. MEM x t' ==> h' < x`)) THEN
    REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    UNDISCH_TAC `h INSERT set_of_list (t:int list) =
                 h' INSERT set_of_list t'` THEN
    REWRITE_TAC[EXTENSION; IN_INSERT] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `h:int` th) THEN
                         MP_TAC(SPEC `h':int` th)) THEN
    MESON_TAC[INT_LT_ANTISYM; INT_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `h' INSERT set_of_list (t:int list) =
               h' INSERT set_of_list t'` THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_SET_OF_LIST] THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

(* the strictly increasing lists with elements in a finite set *)
let VCX_FINITE_INCREASING = prove
 (`!s. FINITE s
       ==> FINITE {l:int list | PAIRWISE (<) l
         /\ set_of_list l SUBSET s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`set_of_list:int list->int->bool`;
                 `{l:int list | PAIRWISE (<) l
                   /\ set_of_list l SUBSET s}`]
    FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
     MESON_TAC[VCX_PAIRWISE_SET_OF_LIST_INJ];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{t:int->bool | t SUBSET s}` THEN
  ASM_SIMP_TAC[FINITE_POWERSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

(* for a strictly increasing list, the subsequences are the strictly
   increasing lists of its elements *)
let SUBSEQUENCE_INCREASING = prove
 (`!l m. PAIRWISE (<) m
         ==> (subsequence l m <=> PAIRWISE (<) l
           /\ ALL (\v. MEM v m) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subsequence] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:num list` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[PAIRWISE_MAP; ALL_MAP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PAIRWISE_IMPLIES THEN
       EXISTS_TAC `(<):num->num->bool` THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      ASM_MESON_TAC[VCX_PAIRWISE_EL];
      REWRITE_TAC[GSYM ALL_MEM; o_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      ASM_MESON_TAC[MEM_EL]];
    ALL_TAC] THEN
  SPEC_TAC(`l:int list`,`l:int list`) THEN
  LIST_INDUCT_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `[]:num list` THEN
    REWRITE_TAC[PAIRWISE; ALL; MAP];
    ALL_TAC] THEN
  REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num list` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (i:num) p` THEN
  ASM_REWRITE_TAC[PAIRWISE; ALL; MAP] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < LENGTH (m:int list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:int) < EL j m` MP_TAC THENL
   [UNDISCH_TAC `ALL ((<) (h:int)) t` THEN
     REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[MEM_MAP] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISJ_CASES_TAC(ARITH_RULE `i < j \/ j = i \/ j < i:num`) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM DISJ_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_LT_REFL] THEN
  ASM_MESON_TAC[VCX_PAIRWISE_EL; INT_LT_ANTISYM]);;

(* increasing_bounded k l: strictly increasing, with elements at most k *)
let VCX_INCREASING_BOUNDED = prove
 (`!k l. increasing_bounded k l <=>
         PAIRWISE (<) l /\ ALL (\v. v <= k) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[increasing_bounded; PAIRWISE; ALL] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`t:int list`,`t:int list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[increasing_bounded; PAIRWISE; ALL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM] THEN
  MESON_TAC[INT_LT_TRANS; INT_LT_IMP_LE; INT_LE_TRANS]);;

(* increasing_vertices k l: strictly increasing, with elements in
   [0, k] *)
let VCX_INCREASING_VERTICES = prove
 (`!k l. increasing_vertices k l <=>
         PAIRWISE (<) l /\ ALL (\v. &0 <= v /\ v <= k) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[increasing_vertices; VCX_INCREASING_BOUNDED] THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[PAIRWISE; ALL; HD; NOT_CONS_NIL; INT_GE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[INT_LT_IMP_LE; INT_LE_TRANS]);;

(* the fold of max is at least the start and all elements *)
let VCX_FOLD_MAX = prove
 (`!l a v. a <= list_fold_left max a l /\
           (MEM v l ==> v <= list_fold_left max a l)`,
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_fold_left; MEM; INT_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`max a h`; `v:int`] th) THEN
    MP_TAC(SPECL [`max a h`; `h:int`] th)) THEN
  MP_TAC(INT_ARITH `!a h:int. a <= max a h /\ h <= max a h`) THEN
  MESON_TAC[INT_LE_TRANS]);;

(* the facets of valid facets are strictly increasing and
   nonnegative *)
let VCX_VALID_FACETS = prove
 (`!fs f. valid_facets fs /\ MEM f fs
          ==> ~(f = []) /\ PAIRWISE (<) f /\ ALL (\v. &0 <= v) f`,
  REWRITE_TAC[valid_facets; GSYM ALL_MEM; VCX_INCREASING_VERTICES] THEN
  MESON_TAC[]);;

(* a subsequence of a vertex list, if nonempty, is a vertex list with
   its elements in the list *)
let VCX_SUBSEQUENCE_VERTEX_LIST = prove
 (`!l m. ~(l = []) /\ PAIRWISE (<) m /\ ALL (\v. &0 <= v) m /\
         subsequence l m
         ==> vertex_list l /\ ALL (\v. MEM v m) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `m:int list`] SUBSEQUENCE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[vertex_list] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* subsequences of subsequences of a strictly increasing list *)
let VCX_SUBSEQUENCE_TRANS = prove
 (`!l m f. PAIRWISE (<) f /\ subsequence m f /\ subsequence l m
           ==> subsequence l f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int list`; `f:int list`] SUBSEQUENCE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `m:int list`] SUBSEQUENCE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBSEQUENCE_INCREASING] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* the subsequences of a strictly increasing list form a finite set *)
let VCX_FINITE_SUBSEQUENCES = prove
 (`!f. PAIRWISE (<) f ==> FINITE {l | subsequence l f}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{l:int list | PAIRWISE (<) l /\
                            set_of_list l SUBSET set_of_list f}` THEN
  SIMP_TAC[VCX_FINITE_INCREASING; FINITE_SET_OF_LIST] THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; SUBSEQUENCE_INCREASING] THEN
  REWRITE_TAC[IN_SET_OF_LIST; GSYM ALL_MEM] THEN MESON_TAC[]);;

let VERTEX_COMPLEX_FACET_SIMPLICES = prove
 (`!fs. valid_facets fs ==> vertex_complex (facet_simplices fs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[vertex_complex; facet_simplices; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS {{l | subsequence l f} |
      f IN set_of_list fs}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN
      SIMP_TAC[FINITE_FINITE_UNIONS; FINITE_IMAGE;
        FINITE_SET_OF_LIST] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_SET_OF_LIST] THEN
      ASM_MESON_TAC[VCX_FINITE_SUBSEQUENCES; VCX_VALID_FACETS];
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_SET_OF_LIST] THEN
      X_GEN_TAC `l:int list` THEN
      DISCH_THEN(X_CHOOSE_TAC `f:int list` o CONJUNCT2) THEN
      EXISTS_TAC `{l | subsequence l (f:int list)}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`l:int list`; `m:int list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `f:int list` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`fs:(int list)list`;
      `f:int list`] VCX_VALID_FACETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `subsequence (l:int list) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[VCX_SUBSEQUENCE_TRANS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[VCX_SUBSEQUENCE_VERTEX_LIST]; ASM_MESON_TAC[]]]);;

let VERTEX_COMPLEX_SIMPLEX_FACES = prove
 (`!l. vertex_list l ==> vertex_complex (simplex_faces l)`,
  GEN_TAC THEN REWRITE_TAC[vertex_list] THEN STRIP_TAC THEN
  REWRITE_TAC[vertex_complex; simplex_faces; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m | subsequence m (l:int list)}` THEN
    ASM_SIMP_TAC[VCX_FINITE_SUBSEQUENCES] THEN SET_TAC[];
    ASM_MESON_TAC[VCX_SUBSEQUENCE_VERTEX_LIST];
    ASM_MESON_TAC[VCX_SUBSEQUENCE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The index lists list_init n (\i. i), sums of chains over them, and the   *)
(* faces of vertex lists.                                                    *)
(* ------------------------------------------------------------------------- *)

(* list_init_num (k + 1) f starts with f 0 *)
let VCX_LIST_INIT_NUM_CONS = prove
 (`!k (f:int->A). list_init_num (SUC k) f =
                  CONS (f (&0)) (list_init_num k (\i. f (i + &1)))`,
  INDUCT_TAC THEN ONCE_REWRITE_TAC[list_init_num] THEN
  ASM_REWRITE_TAC[list_init_num; APPEND; CONS_11] THEN
  REWRITE_TAC[INT_OF_NUM_SUC]);;

(* list_init (n + 1) f starts with f 0 *)
let VCX_LIST_INIT_CONS = prove
 (`!n (f:int->A). &0 <= n
                  ==> list_init (n + &1) f =
                      CONS (f (&0)) (list_init n (\i. f (i + &1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[list_init; INT_OF_NUM_ADD; INT_ARITH `~(&n:int < &0)`;
              NUM_OF_INT_OF_NUM; GSYM ADD1; VCX_LIST_INIT_NUM_CONS]);;

(* list_init n f is the map of f over the indices *)
let VCX_LIST_INIT_MAP = prove
 (`!n (f:int->A). list_init n f = MAP f (list_init n (\i. i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MAP] THEN SPEC_TAC(`num_of_int n`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[list_init_num; MAP; MAP_APPEND]);;

(* the indices of list_init n (\i. i) *)
let VCX_MEM_LIST_INIT = prove
 (`!n i. MEM i (list_init n (\i. i)) <=> &0 <= i /\ i < n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[list_init] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[MEM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH `~(n < &0)
    ==> &0 <= n`)) THEN
  SPEC_TAC(`n:int`,`n:int`) THEN REWRITE_TAC[GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_init_num; MEM; MEM_APPEND;
    GSYM INT_OF_NUM_SUC] THEN
  ARITH_TAC);;

(* ITLIST over a map *)
let VCX_ITLIST_MAP = prove
 (`!(g:B->C->C) (f:A->B) l b.
     ITLIST g (MAP f l) b = ITLIST (\x. g (f x)) l b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; ITLIST]);;

(* a linear extension of a sum of chains *)
let VCX_SUM_FRAG_EXTEND = prove
 (`!(h:A->B frag) (u:int->A frag) l.
     frag_extend h (ITLIST (\i c. frag_add (u i) c) l frag_0) =
     ITLIST (\i c. frag_add (frag_extend h (u i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; FRAG_EXTEND_0; FRAG_EXTEND_ADD]);;

(* sums of chains with the same terms *)
let VCX_SUM_EQ = prove
 (`!(u:int->A frag) v l.
     (!i. MEM i l ==> u i = v i)
     ==> ITLIST (\i c. frag_add (u i) c) l frag_0 =
         ITLIST (\i c. frag_add (v i) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

(* a sum of negated chains *)
let VCX_SUM_NEG = prove
 (`!(u:int->A frag) l.
     ITLIST (\i c. frag_add (frag_neg (u i)) c) l frag_0 =
     frag_neg (ITLIST (\i c. frag_add (u i) c) l frag_0)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  CONV_TAC FRAG_MODULE);;

(* a sum of zero chains *)
let VCX_SUM_ZERO = prove
 (`!l. ITLIST (\i:int c. frag_add frag_0 c) l (frag_0:A frag) = frag_0`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
    CONV_TAC FRAG_MODULE);;

(* the support of a sum of chains *)
let VCX_SUM_SUPPORT = prove
 (`!(u:int->A frag) l s.
     (!i. MEM i l ==> frag_support (u i) SUBSET s)
     ==> frag_support (ITLIST (\i c. frag_add (u i) c) l frag_0)
         SUBSET s`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support ((u:int->A frag) h) UNION
              frag_support (ITLIST (\i c. frag_add (u i) c) t
                frag_0)` THEN
  REWRITE_TAC[FRAG_SUPPORT_ADD; UNION_SUBSET] THEN ASM_MESON_TAC[]);;

(* list_filteri_from with a shifted start *)
let VCX_FILTERI_FROM_SHIFT = prove
 (`!l k (p:int->A->bool).
     list_filteri_from (k + &1) p l = list_filteri_from k (\j. p
       (j + &1)) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[list_filteri_from]);;

(* list_filteri_from depends only on p at the indices from k on *)
let VCX_FILTERI_FROM_EQ = prove
 (`!l k (p:int->A->bool) q.
     (!j x. k <= j ==> (p j x <=> q j x))
     ==> list_filteri_from k p l = list_filteri_from k q l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j x. k + &1 <= j ==> ((p:int->A->bool) j x <=> q j x)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `k + &1 <= j ==> k <= j:int`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k + &1`; `p:int->A->bool`;
    `q:int->A->bool`]) THEN
  ASM_SIMP_TAC[INT_LE_REFL]);;

(* the elements of list_filteri_from are elements of the list, and it
   keeps the order *)
let VCX_FILTERI_FROM_SUBLIST = prove
 (`!l k (p:int->A->bool) R.
     (!x. MEM x (list_filteri_from k p l) ==> MEM x l) /\
     (PAIRWISE R l ==> PAIRWISE R (list_filteri_from k p l))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MEM; PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* list_filteri_from keeps everything if p holds from k on *)
let VCX_FILTERI_FROM_ALL = prove
 (`!l k (p:int->A->bool).
     (!j x. k <= j ==> p j x) ==> list_filteri_from k p l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[list_filteri_from] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_REFL; CONS_11] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[INT_ARITH `k + &1 <= j ==> k <= j:int`]);;

(* the faces of CONS v l *)
let VCX_VERTICES_FACE_CONS = prove
 (`(!v l. vertices_face (&0) (CONS v l) = l) /\
   (!i v l. &0 <= i
            ==> vertices_face (i + &1) (CONS v l) =
                CONS v (vertices_face i l))`,
  REWRITE_TAC[vertices_face; list_filteri; list_filteri_from] THEN
  REWRITE_TAC[VCX_FILTERI_FROM_SHIFT] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= i ==> ~(&0 = i + &1)`] THEN
  REWRITE_TAC[CONS_11] THENL
   [MATCH_MP_TAC VCX_FILTERI_FROM_ALL;
    MATCH_MP_TAC VCX_FILTERI_FROM_EQ] THEN
  REPEAT GEN_TAC THEN INT_ARITH_TAC);;

(* the length of a face of a list *)
let VCX_VERTICES_FACE_LENGTH = prove
 (`!l i. &0 <= i /\ i < &(LENGTH l)
         ==> &(LENGTH (vertices_face i l)) = &(LENGTH l) - &1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
    [INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = &0` THEN
  ASM_REWRITE_TAC[VCX_VERTICES_FACE_CONS; GSYM INT_OF_NUM_SUC] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i = (i - &1) + &1` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VCX_VERTICES_FACE_CONS; INT_ARITH
    `&0 <= i /\ ~(i = &0) ==> &0 <= i - &1`; LENGTH;
    GSYM INT_OF_NUM_SUC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - &1`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]);;

(* a face of a strictly increasing list is a subsequence of it *)
let VCX_VERTICES_FACE_SUBSEQUENCE = prove
 (`!l i. PAIRWISE (<) l ==> subsequence (vertices_face i l) l`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUBSEQUENCE_INCREASING] THEN
  REWRITE_TAC[vertices_face; list_filteri; GSYM ALL_MEM] THEN
  ASM_MESON_TAC[VCX_FILTERI_FROM_SUBLIST]);;

(* the faces of an n-simplex l (n >= 1) are (n-1)-simplices of the
   faces of l *)
let VCX_VERTICES_FACE_IN = prove
 (`!l n i. vertex_list l /\ &(LENGTH l) = n + &1 /\ &1 <= n /\
           &0 <= i /\ i <= n
           ==> vertices_face i l IN simplex_faces l /\
               &(LENGTH (vertices_face i l)) = (n - &1) + &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vertex_list] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `i:int`] VCX_VERTICES_FACE_LENGTH) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[simplex_faces; IN_ELIM_THM;
               VCX_VERTICES_FACE_SUBSEQUENCE] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `LENGTH:int list->num`) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* the boundary of an n-simplex l is a chain of the faces of l *)
let VCX_BOUNDARY_SUPPORT = prove
 (`!l n. vertex_list l /\ &(LENGTH l) = n + &1
         ==> frag_support (vertex_boundary n l) SUBSET
             vertex_generators (simplex_faces l) (n - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vertex_boundary] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  MATCH_MP_TAC VCX_SUM_SUPPORT THEN
  REWRITE_TAC[VCX_MEM_LIST_INIT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{Gmsm (Vertices (vertices_face i l))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (frag_of (Gmsm (Vertices
      (vertices_face i l))))` THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF; SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SING_SUBSET; vertex_generators; IN_ELIM_THM] THEN
  EXISTS_TAC `vertices_face i l` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VCX_VERTICES_FACE_IN THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* the generators of a vertex complex contain those of the faces of its
   simplices *)
let VCX_GENERATORS_FACES = prove
 (`!K l n. vertex_complex K /\ l IN K
           ==> vertex_generators (simplex_faces l) n SUBSET
               vertex_generators K n`,
  REWRITE_TAC[vertex_complex; vertex_generators; simplex_faces] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* list_init (m + 1) f ends with f m *)
let VCX_LIST_INIT_SUC = prove
 (`!m (f:int->A). list_init (&m + &1) f = APPEND (list_init (&m)
   f) [f (&m)]`,
  REWRITE_TAC[list_init; INT_OF_NUM_ADD; INT_ARITH `~(&n:int < &0)`;
              NUM_OF_INT_OF_NUM; GSYM ADD1; list_init_num]);;

(* a sum of chains with an accumulator *)
let VCX_SUM_ACC = prove
 (`!(u:int->A frag) l c.
     ITLIST (\i c. frag_add (u i) c) l c =
     frag_add (ITLIST (\i c. frag_add (u i) c) l frag_0) c`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN
  GEN_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
    CONV_TAC FRAG_MODULE);;

(* a multiple of a sum of chains *)
let VCX_SUM_CMUL = prove
 (`!a (u:int->A frag) l.
     frag_cmul a (ITLIST (\i c. frag_add (u i) c) l frag_0) =
     ITLIST (\i c. frag_add (frag_cmul a (u i)) c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ITLIST] THEN
  TRY(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN CONV_TAC FRAG_MODULE);;

(* a sum of sums of chains *)
let VCX_SUM_ADD = prove
 (`!(u:int->A frag) v l.
     ITLIST (\i c. frag_add (frag_add (u i) (v i)) c) l frag_0 =
     frag_add (ITLIST (\i c. frag_add (u i) c) l frag_0)
              (ITLIST (\i c. frag_add (v i) c) l frag_0)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ITLIST] THEN
  TRY(FIRST_X_ASSUM SUBST1_TAC) THEN CONV_TAC FRAG_MODULE);;

(* the sign changes from i to i + 1 *)
let VCX_SIGN_POWER_SUC = prove
 (`!i. &0 <= i ==> sign_power (i + &1) = --sign_power i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SIGN_POWER; INT_ARITH `&0 <= i ==> &0 <= i + &1`] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; GSYM ADD1;
    INT_POW] THEN
  INT_ARITH_TAC);;

(* a sum over a list with one more index *)
let VCX_SUM_APPEND1 = prove
 (`!(u:int->A frag) l x.
     ITLIST (\i c. frag_add (u i) c) (APPEND l [x]) frag_0 =
     frag_add (ITLIST (\i c. frag_add (u i) c) l frag_0) (u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  ONCE_REWRITE_TAC[VCX_SUM_ACC] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add x frag_0 = x:A frag`]);;

(* a sum of multiples of sums *)
let VCX_SUM_CMUL_ADD = prove
 (`!(s:int->int) (x:int->A frag) y l.
     ITLIST (\i c. frag_add (frag_cmul (s i) (frag_add (x i) (y i))) c)
       l frag_0 =
     frag_add (ITLIST (\i c. frag_add (frag_cmul (s i) (x i))
       c) l frag_0)
              (ITLIST (\i c. frag_add (frag_cmul (s i) (y i)) c)
                l frag_0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VCX_SUM_ADD] THEN
  MATCH_MP_TAC VCX_SUM_EQ THEN REPEAT STRIP_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* the double sum of d o d: sum over i <= n and j < n of
   (-1)^(i+j) a i j vanishes when a i j = a j (i-1) for j < i (the
   bijection (i,j) -> (j,i-1) of Theorem "The normalized chain
   complex") *)
let VCX_DOUBLE_SUM = prove
 (`!(a:int->int->A frag) n.
     &0 <= n /\ (!i j. &0 <= j /\ j < i /\ i <= n
       ==> a i j = a j (i - &1))
     ==> ITLIST (\i c. frag_add
                  (frag_cmul (sign_power i)
                     (ITLIST (\j c. frag_add
                                (frag_cmul (sign_power j) (a i j)) c)
                        (list_init n (\j. j)) frag_0)) c)
           (list_init (n + &1) (\i. i)) frag_0 = frag_0`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[VCX_LIST_INIT_SUC] THEN
    REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM;
      list_init_num;
                APPEND; ITLIST] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  REWRITE_TAC[VCX_LIST_INIT_SUC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; VCX_LIST_INIT_SUC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VCX_LIST_INIT_SUC; VCX_SUM_APPEND1]) THEN
  REWRITE_TAC[VCX_SUM_APPEND1; VCX_SUM_CMUL_ADD] THEN
  SUBGOAL_THEN
   `!j. &0 <= j /\ j <= &n
        ==> (a:int->int->A frag) (&n + &1) j = a j (&n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
     REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&n + &1:int`; `n':num`]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1:int = x`;
                INT_LE_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_POS; INT_LE_REFL] THEN
  SUBGOAL_THEN
   `ITLIST (\j c. frag_add (frag_cmul (sign_power j)
                     ((a:int->int->A frag) (&n + &1) j)) c)
      (list_init (&n) (\j. j)) frag_0 =
    ITLIST (\j c. frag_add (frag_cmul (sign_power j) (a j (&n))) c)
      (list_init (&n) (\j. j)) frag_0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VCX_SUM_EQ THEN REWRITE_TAC[VCX_MEM_LIST_INIT] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (\i c. frag_add (frag_cmul (sign_power i)
                     (frag_cmul (sign_power (&n))
                        ((a:int->int->A frag) i (&n)))) c)
      (list_init (&n) (\i. i)) frag_0 =
    frag_cmul (sign_power (&n))
      (ITLIST (\j c. frag_add (frag_cmul (sign_power j) (a j (&n))) c)
         (list_init (&n) (\j. j)) frag_0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VCX_SUM_CMUL] THEN MATCH_MP_TAC VCX_SUM_EQ THEN
    REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SIMP_TAC[VCX_SIGN_POWER_SUC; INT_POS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (FRAG_MODULE
    `frag_add x y = frag_0 ==> x = frag_sub (frag_add x y) y:A
      frag`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE);;

(* d o d = 0 on a simplex of a vertex complex (Lemma "Chains of
   complexes", as in Theorem "The normalized chain complex", with the
   list lemma VERTICES_FACE_FACE) *)
let VCX_BOUNDARY_BOUNDARY = prove
 (`!l n. &(LENGTH l) = n + &1
         ==> frag_extend (\g. vertex_boundary (n - &1)
           (generator_vertices g))
               (vertex_boundary n l) = frag_0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n - &1 < &1` THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN ASM_REWRITE_TAC[vertex_boundary];
    ALL_TAC] THEN
  ASM_SIMP_TAC[vertex_boundary; INT_ARITH `~(n - &1 < &1)
    ==> ~(n < &1)`;
               VCX_SUM_FRAG_EXTEND; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF;
               GENERATOR_VERTICES; INT_ARITH `(n - &1) + &1 = n`] THEN
  MATCH_MP_TAC VCX_DOUBLE_SUM THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VERTICES_FACE_FACE THEN
  ASM_REWRITE_TAC[list_length] THEN ASM_ARITH_TAC);;

(* Lemma "Chains of complexes" *)
let GROUP_COMPLEX_VERTEX_CHAINS = prove
 (`!K. vertex_complex K ==> group_complex (vertex_chains K)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[vertex_chains; group_complex;
    ABELIAN_FREE_ABELIAN_GROUP] THEN
  SUBGOAL_THEN
   `!n g. g IN vertex_generators K n
          ==> frag_support (vertex_boundary n (generator_vertices g))
              SUBSET vertex_generators K (n - &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[vertex_generators; FORALL_IN_GSPEC;
     GENERATOR_VERTICES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `vertex_generators (simplex_faces l) (n - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VCX_BOUNDARY_SUPPORT THEN
       ASM_MESON_TAC[vertex_complex];
      REWRITE_TAC[GSYM vertex_generators] THEN
      MATCH_MP_TAC VCX_GENERATORS_FACES THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FRAG_EXTEND_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN X_GEN_TAC `g:generator` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `g IN vertex_generators K n` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[vertex_generators; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GENERATOR_VERTICES;
    INT_ARITH `n - &2 = (n - &1) - &1`] THEN
  MATCH_MP_TAC VCX_BOUNDARY_BOUNDARY THEN ASM_REWRITE_TAC[]);;

(* the chains with support in a subset of the generators form a subgroup
   of the free abelian group *)
let VCX_FREE_ABELIAN_SUBGROUP = prove
 (`!s t:A->bool.
     s SUBSET t
     ==> group_carrier (free_abelian_group s) subgroup_of
         free_abelian_group t /\
         subgroup_generated (free_abelian_group t)
           (group_carrier (free_abelian_group s)) =
         free_abelian_group s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET;
                FRAG_SUPPORT_0; NOT_IN_EMPTY; FRAG_SUPPORT_NEG] THEN
    REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      MP_TAC(ISPECL [`x:A frag`; `y:A frag`] FRAG_SUPPORT_ADD) THEN
      ASM SET_TAC[]];
    SIMP_TAC[GROUPS_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; FREE_ABELIAN_GROUP]]);;

(* the generators of a vertex complex grow with the complex *)
let VCX_GENERATORS_MONO = prove
 (`!K L n. L SUBSET K ==> vertex_generators L n SUBSET
   vertex_generators K n`,
  REWRITE_TAC[vertex_generators] THEN SET_TAC[]);;

let VERTEX_CHAINS_SUBCOMPLEX = prove
 (`!K L n. L SUBSET K
           ==> group_carrier (FST (vertex_chains L) n) SUBSET
               group_carrier (FST (vertex_chains K) n) /\
               FST (vertex_chains L) n =
               subgroup_generated (FST (vertex_chains K) n)
                 (group_carrier (FST (vertex_chains L) n)) /\
               SND (vertex_chains L) = SND (vertex_chains K)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[vertex_chains] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP VCX_GENERATORS_MONO) THEN
  DISCH_THEN(MP_TAC o MATCH_MP VCX_FREE_ABELIAN_SUBGROUP) THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The chains of complex_set fs are those of the vertex complex.             *)
(* ------------------------------------------------------------------------- *)

(* list_filter_map of a function that always gives SOME *)
let VCX_FILTER_MAP_SOME = prove
 (`!(f:A->B) l. list_filter_map (\x. SOME (f x)) l = MAP f l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_filter_map; MAP] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

(* the chain of a list of terms (a i, g i) *)
let VCX_TERMS_CHAIN_MAP = prove
 (`!(a:int->int) g l.
     terms_chain (MAP (\i. a i,g i) l) =
     ITLIST (\i c. frag_add (frag_cmul (a i) (frag_of (g i)))
       c) l frag_0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; ITLIST; terms_chain]);;

(* the generators of the chains of a simplicial set *)
let VCX_CHAINS_MEMBER = prove
 (`!s n g. complex_member (chains s) n g <=>
           ?x. g = Gmsm x /\ simplicial_member s n x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[chains; chain_complex] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[complex_member] THEN
  STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1 generator_CASES)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "generator"; injectivity "generator"] THEN
  MESON_TAC[]);;

(* the chain of the differential of a Vertices simplex whose faces are
   those of Delta: the boundary of the vertex list (the definition of
   chains, as in Theorem "The normalized chain complex") *)
let VCX_CHAINS_DIFFERENTIAL = prove
 (`!s n l.
     (!i. face s i n (Vertices l) =
          Absm (Dgop []) (Vertices (vertices_face i l)))
     ==> chain_of (differential (chains s) n (Gmsm (Vertices l))) =
         vertex_boundary n l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[chains; chain_complex] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[differential] THEN
  CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[injectivity "simplex"; EXISTS_REFL;
    VCX_FILTER_MAP_SOME] THEN
  REWRITE_TAC[vertex_boundary] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[COMBINATION_ZERO; INT_ARITH `n <= &0
     ==> n < &1`] THEN
    ASM_SIMP_TAC[INT_ARITH `n <= &0 ==> n < &1`];
    ASM_SIMP_TAC[INT_ARITH `~(n <= &0) ==> ~(n < &1)`]] THEN
  MP_TAC(ISPECL [`\n:int g:generator. T`; `n - &1`;
    `MAP (\i. sign_power i,Gmsm (Vertices (vertices_face i l)))
         (list_init (n + &1) (\i. i))`] COMBINATION_OF_TERMS) THEN
  SIMP_TAC[VCX_TERMS_CHAIN_MAP]);;

(* the simplices and faces of complex_set fs *)
let VCX_COMPLEX_SET = prove
 (`!fs n x i.
     (simplicial_member (complex_set fs) n x <=>
      ?l. x = Vertices l /\ n >= &0 /\ list_length l = n + &1 /\
          complex_simplex fs l) /\
     face (complex_set fs) i n x =
     (match x with
        Vertices l -> Absm (Dgop []) (Vertices (vertices_face i l))
      | _ -> Absm (Dgop []) x)`,
  GEN_TAC THEN REWRITE_TAC[complex_set; simplicial_set] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRUCT_CASES_TAC(ISPEC `fs:(int list)list` list_CASES) THENL
   [ALL_TAC; STRUCT_CASES_TAC(ISPEC `h:int list` list_CASES)] THENL
   [CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV);
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV);
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV)] THEN
  REWRITE_TAC[simplicial_member; face] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:simplex` (CONJUNCT1 simplex_CASES)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "simplex"; injectivity "simplex"] THEN
  MESON_TAC[]);;

(* the vertices of the facets are at most largest_vertex fs *)
let VCX_LARGEST_VERTEX = prove
 (`!fs f v. MEM f fs /\ MEM v f ==> v <= largest_vertex fs`,
  SUBGOAL_THEN
   `!fs a f v. a <= list_fold_left (\m f. list_fold_left max
     m f) a fs /\
               (MEM f fs /\ MEM v f
                ==> v <= list_fold_left (\m f. list_fold_left max
                  m f) a fs)`
   (fun th -> REWRITE_TAC[largest_vertex] THEN MESON_TAC[th]) THEN
  LIST_INDUCT_TAC THEN
    REWRITE_TAC[list_fold_left; MEM; INT_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`list_fold_left max a h`; `f:int list`;
      `v:int`] th)) THEN
  MP_TAC(SPECL [`h:int list`; `a:int`; `v:int`] VCX_FOLD_MAX) THEN
  MESON_TAC[INT_LE_TRANS]);;

(* the simplices of complex_set fs are those of the vertex complex of
   the facets *)
let VCX_COMPLEX_SET_MEMBER = prove
 (`!fs n x.
     valid_facets fs
     ==> (simplicial_member (complex_set fs) n x <=>
          ?l. x = Vertices l /\ l IN facet_simplices fs /\
              &(LENGTH l) = n + &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VCX_COMPLEX_SET; facet_simplices; IN_ELIM_THM] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `l:int list` THEN
  ASM_CASES_TAC `x = Vertices l` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_simplex; list_length; VCX_INCREASING_VERTICES;
              GSYM EX_MEM; vertex_list] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`fs:(int list)list`;
     `x':int list`] VCX_VALID_FACETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      EXISTS_TAC `x':int list` THEN
        ASM_SIMP_TAC[SUBSEQUENCE_INCREASING]];
    MP_TAC(SPECL [`fs:(int list)list`;
      `f:int list`] VCX_VALID_FACETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `subsequence l (f:int list)` THEN
    ASM_SIMP_TAC[SUBSEQUENCE_INCREASING] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `l:int list` LENGTH_EQ_NIL) THEN
       ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `~(n = 0)
        ==> 1 <= n`)) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
      ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_MESON_TAC[VCX_LARGEST_VERTEX];
      ASM_MESON_TAC[]]]);;

(* the homology depends only on the groups and on the differentials on
   their carriers *)
let VCX_HOMOLOGY_EQ = prove
 (`!(C:int->A group) d C' d' n.
     (!n. C n = C' n) /\
     (!n x. x IN group_carrier (C n) ==> d n x = d' n x)
     ==> complex_homology (C,d) n = complex_homology (C',d') n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `C':int->A group = C` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[complex_homology; group_kernel; group_image] THEN
  BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_MESON_TAC[]);;

let SIMPLICIAL_HOMOLOGY_COMPLEX_SET = prove
 (`!fs n. valid_facets fs
          ==> simplicial_homology (complex_set fs) n =
              complex_homology (vertex_chains (facet_simplices fs)) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[simplicial_homology] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  MATCH_MP_TAC VCX_HOMOLOGY_EQ THEN
  REWRITE_TAC[FST_COMPLEX_OF; SND_COMPLEX_OF; vertex_chains] THEN
  SUBGOAL_THEN
   `!n. {g | complex_member (chains (complex_set fs)) n g} =
        vertex_generators (facet_simplices fs) n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; VCX_CHAINS_MEMBER;
                 VCX_COMPLEX_SET_MEMBER; vertex_generators] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `g:generator` THEN DISCH_TAC THEN
  SUBGOAL_THEN `g IN vertex_generators (facet_simplices fs) n`
    MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[vertex_generators; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GENERATOR_VERTICES] THEN
  MATCH_MP_TAC VCX_CHAINS_DIFFERENTIAL THEN
  REWRITE_TAC[VCX_COMPLEX_SET] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homology of a simplex.                                                *)
(* ------------------------------------------------------------------------- *)

(* the quotient of a subgroup z by a subgroup b of an abelian group, as
   the cosets of b in G of the elements of z *)
let VCX_QUOTIENT_COSETS = prove
 (`!(G:A group) z b.
     abelian_group G /\ z subgroup_of G /\ b subgroup_of G /\ b SUBSET z
     ==> group_carrier (quotient_group (subgroup_generated G z) b) =
         {right_coset G b x | x IN z} /\
         group_id (quotient_group (subgroup_generated G z) b) = b /\
         (!x y. x IN z /\ y IN z
                ==> group_mul (quotient_group
                  (subgroup_generated G z) b)
                      (right_coset G b x) (right_coset G b y) =
                    right_coset G b (group_mul G x y)) /\
         (!x y. x IN z /\ y IN z
                ==> (right_coset G b x = right_coset G b y <=>
                     group_div G x y IN b)) /\
         (!x. x IN z ==> (right_coset G b x = b <=> x IN b)) /\
         (!c. c IN group_carrier (quotient_group
           (subgroup_generated G z) b)
              ==> (@x. x IN c) IN z
                /\ right_coset G b (@x. x IN c) = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G z) = (z:A->bool) /\
                group_mul (subgroup_generated G z) = group_mul G /\
                group_div (subgroup_generated G z) = group_div G /\
                right_coset (subgroup_generated G z) = right_coset G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED;
                FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) normal_subgroup_of subgroup_generated G z`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `abelian_group (subgroup_generated (G:A group) z)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED];
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(z:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d /\ e /\ (a /\ e ==> f)
                     ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (G:A group) z`; `b:A->bool`;
      `x:A`; `y:A`]
      QUOTIENT_GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (G:A group) z`; `b:A->bool`;
      `x:A`; `y:A`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (G:A group) z`;
      `b:A->bool`; `x:A`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN X_GEN_TAC `c:A->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:A) IN c` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RIGHT_COSET_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `(@x. x IN c) IN (c:A->bool)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`@x:A. x IN c`,`y:A`) THEN GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated (G:A group) z`; `b:A->bool`;
     `x:A`] RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subgroup_generated (G:A group) z`; `b:A->bool`; `y:A`;
    `x:A`] RIGHT_COSET_EQ) THEN
  MP_TAC(ISPECL [`subgroup_generated (G:A group) z`; `b:A->bool`; `y:A`;
    `x:A`] IN_RIGHT_COSET) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; group_div]);;

(* sign_power 0 = 1 *)
let VCX_SIGN_POWER_0 = prove
 (`sign_power (&0) = &1`,
  SIMP_TAC[SIGN_POWER; INT_LE_REFL; NUM_OF_INT_OF_NUM; INT_POW]);;

(* the boundary of the cone v l: l minus the cone on the boundary of l
   (with all faces of l, also for n = 0) *)
let VCX_BOUNDARY_CONS = prove
 (`!v l n.
     &0 <= n
     ==> vertex_boundary (n + &1) (CONS v l) =
         frag_sub (frag_of (Gmsm (Vertices l)))
           (ITLIST (\i c. frag_add
                     (frag_cmul (sign_power i)
                        (frag_of (Gmsm (Vertices (CONS v
                           (vertices_face i l)))))) c)
              (list_init (n + &1) (\i. i)) frag_0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vertex_boundary; INT_ARITH `&0 <= n
    ==> ~(n + &1 < &1)`] THEN
  MP_TAC(ISPECL [`n + &1`; `\i:int. i`] VCX_LIST_INIT_CONS) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 <= n ==> &0 <= n + &1`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ISPECL [`n + &1`; `\i:int. i + &1`]
    VCX_LIST_INIT_MAP] THEN
  REWRITE_TAC[ITLIST; VCX_ITLIST_MAP; VCX_VERTICES_FACE_CONS;
              VCX_SIGN_POWER_0] THEN
  SUBGOAL_THEN
   `ITLIST (\x c. frag_add (frag_cmul (sign_power (x + &1))
              (frag_of (Gmsm (Vertices (vertices_face (x + &1)
                 (CONS v l)))))) c)
      (list_init (n + &1) (\i. i)) frag_0 =
    ITLIST (\i c. frag_add (frag_neg (frag_cmul (sign_power i)
              (frag_of (Gmsm (Vertices (CONS v (vertices_face i
                l))))))) c)
      (list_init (n + &1) (\i. i)) frag_0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VCX_SUM_EQ THEN REWRITE_TAC[VCX_MEM_LIST_INIT] THEN
    SIMP_TAC[VCX_SIGN_POWER_SUC; VCX_VERTICES_FACE_CONS] THEN
    REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    REWRITE_TAC[VCX_SUM_NEG] THEN CONV_TAC FRAG_MODULE]);;

(* the cone with the first vertex v0 of l0 on a face l of l0: a face of
   l0 if v0 is not in l, and l starts with v0 otherwise *)
let VCX_CONE_SIMPLEX = prove
 (`!l0 l. vertex_list l0 /\ l IN simplex_faces l0
          ==> (~MEM (HD l0) l ==> CONS (HD l0) l IN simplex_faces l0) /\
              (MEM (HD l0) l
               ==> l = CONS (HD l0) (TL l) /\ ~MEM (HD l0) (TL l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vertex_list; simplex_faces;
    IN_ELIM_THM] THEN
  STRUCT_CASES_TAC(ISPEC `l0:int list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD] THEN STRIP_TAC THEN
  UNDISCH_TAC `subsequence l (CONS (h:int) t)` THEN
  ASM_SIMP_TAC[SUBSEQUENCE_INCREASING] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM; PAIRWISE] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `MEM (h:int) l` THEN
  UNDISCH_TAC `PAIRWISE (<) (l:int list)` THEN
  UNDISCH_TAC `!x:int. MEM x l ==> x = h \/ MEM x t` THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM; HD; TL; CONS_11] THEN
  ASM_MESON_TAC[INT_LT_ANTISYM; INT_LT_REFL]);;

(* the cone maps n-chains of the faces of l0 to (n+1)-chains *)
let VCX_CONE_CHAINS = prove
 (`!l0 n x.
     vertex_list l0 /\
     frag_support x SUBSET vertex_generators (simplex_faces l0) n
     ==> frag_support
           (frag_extend
              (\g. if MEM (HD l0) (generator_vertices g) then frag_0
                   else frag_of (Gmsm (Vertices
                          (CONS (HD l0) (generator_vertices g))))) x)
         SUBSET vertex_generators (simplex_faces l0) (n + &1)`,
  REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
  EXISTS_TAC `vertex_generators (simplex_faces l0) n` THEN
  ASM_REWRITE_TAC[vertex_generators; FORALL_IN_GSPEC;
    GENERATOR_VERTICES] THEN
  X_GEN_TAC `l:int list` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[FRAG_SUPPORT_0; EMPTY_SUBSET; FRAG_SUPPORT_OF;
    SING_SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `CONS (HD l0) (l:int list)` THEN
  ASM_MESON_TAC[VCX_CONE_SIMPLEX; LENGTH; INT_OF_NUM_SUC]);;

(* d h + h d = 1 on an n-simplex of the faces of l0 (n >= 1), for the
   cone h with vertex v0 (Lemma "The simplicial homology of a
   simplex") *)
let VCX_CONE_IDENTITY = prove
 (`!l0 l n.
     vertex_list l0 /\ l IN simplex_faces l0 /\ &(LENGTH l) = n + &1 /\
     &1 <= n
     ==> frag_add
           (frag_extend (\g. vertex_boundary (n + &1)
             (generator_vertices g))
              (if MEM (HD l0) l then frag_0
               else frag_of (Gmsm (Vertices (CONS (HD l0) l)))))
           (frag_extend
              (\g. if MEM (HD l0) (generator_vertices g) then frag_0
                   else frag_of (Gmsm (Vertices
                          (CONS (HD l0) (generator_vertices g)))))
              (vertex_boundary n l)) =
         frag_of (Gmsm (Vertices l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l0:int list`; `l:int list`] VCX_CONE_SIMPLEX) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REWRITE_TAC[FRAG_EXTEND_0] THEN
    SUBGOAL_THEN `n = (n - &1) + &1` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VCX_BOUNDARY_CONS; INT_ARITH `&1 <= n
      ==> &0 <= n - &1`;
                 FRAG_EXTEND_SUB; FRAG_EXTEND_OF; GENERATOR_VERTICES;
                 VCX_SUM_FRAG_EXTEND; FRAG_EXTEND_CMUL; MEM] THEN
    REWRITE_TAC[FRAG_MODULE `frag_cmul a frag_0 = frag_0:A frag`;
                VCX_SUM_ZERO] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[FRAG_EXTEND_OF; GENERATOR_VERTICES; VCX_BOUNDARY_CONS;
               INT_ARITH `&1 <= n ==> &0 <= n`] THEN
  ASM_SIMP_TAC[vertex_boundary; INT_ARITH `&1 <= n ==> ~(n < &1)`;
               VCX_SUM_FRAG_EXTEND; FRAG_EXTEND_CMUL; FRAG_EXTEND_OF;
               GENERATOR_VERTICES] THEN
  MATCH_MP_TAC(FRAG_MODULE
   `y = x ==> frag_add (frag_sub z x) y = z:A frag`) THEN
  MATCH_MP_TAC VCX_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[vertices_face; list_filteri;
    VCX_FILTERI_FROM_SUBLIST]);;

(* d h = 1 - (the class of v0 times the augmentation) on a vertex of
   l0 *)
let VCX_CONE_VERTEX = prove
 (`!l0 l.
     vertex_list l0 /\ l IN simplex_faces l0 /\ LENGTH l = 1
     ==> frag_extend (\g. vertex_boundary (&0 + &1)
       (generator_vertices g))
           (if MEM (HD l0) l then frag_0
            else frag_of (Gmsm (Vertices (CONS (HD l0) l)))) =
         frag_sub (frag_of (Gmsm (Vertices l)))
                  (frag_of (Gmsm (Vertices [HD l0])))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l0:int list`; `l:int list`] VCX_CONE_SIMPLEX) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `TL l:int list = []` SUBST1_TAC THENL
     [UNDISCH_TAC `LENGTH (l:int list) = 1` THEN
      STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
      REWRITE_TAC[LENGTH; TL; ONE; SUC_INJ; LENGTH_EQ_NIL; NOT_SUC];
      REWRITE_TAC[FRAG_EXTEND_0] THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SIMP_TAC[FRAG_EXTEND_OF; GENERATOR_VERTICES; VCX_BOUNDARY_CONS;
           INT_LE_REFL] THEN
  REWRITE_TAC[INT_ADD_LID] THEN
  MP_TAC(ISPECL [`&0`; `\i:int. i`] VCX_LIST_INIT_CONS) THEN
  REWRITE_TAC[INT_LE_REFL; INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[list_init; INT_LT_REFL; NUM_OF_INT_OF_NUM; list_init_num;
              ITLIST; VCX_SIGN_POWER_0] THEN
  UNDISCH_TAC `LENGTH (l:int list) = 1` THEN
  STRUCT_CASES_TAC(ISPEC `l:int list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `~(0 = 1) /\ (SUC n = 1 <=> n = 0)`;
              LENGTH_EQ_NIL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VCX_VERTICES_FACE_CONS] THEN CONV_TAC FRAG_MODULE);;

(* a linear identity of chains, for the inductions over chains *)
let VCX_FRAG_ADD_SUB = prove
 (`!a b c d x y:A frag.
     frag_add a b = x /\ frag_add c d = y
     ==> frag_add (frag_sub a c) (frag_sub b d) = frag_sub x y`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  CONV_TAC FRAG_MODULE);;

(* d h + h d = 1 on the n-chains of the faces of l0 (n >= 1) *)
let VCX_CONE_HOMOTOPY = prove
 (`!l0 n x.
     vertex_list l0 /\ &1 <= n /\
     frag_support x SUBSET vertex_generators (simplex_faces l0) n
     ==> frag_add
           (frag_extend (\g. vertex_boundary (n + &1)
             (generator_vertices g))
              (frag_extend
                 (\g. if MEM (HD l0) (generator_vertices g) then frag_0
                      else frag_of (Gmsm (Vertices
                             (CONS (HD l0)
                               (generator_vertices g))))) x))
           (frag_extend
              (\g. if MEM (HD l0) (generator_vertices g) then frag_0
                   else frag_of (Gmsm (Vertices
                          (CONS (HD l0) (generator_vertices g)))))
              (frag_extend (\g. vertex_boundary n
                (generator_vertices g))
                 x)) =
         x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    DISCH_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REWRITE_TAC[vertex_generators; FORALL_IN_GSPEC;
      GENERATOR_VERTICES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VCX_CONE_IDENTITY THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[VCX_FRAG_ADD_SUB]]);;

(* the augmentation: the class of v0 times the sum of the
   coefficients *)
let VCX_CONE_AUGMENTATION = prove
 (`!l0 x.
     vertex_list l0 /\
     frag_support x SUBSET vertex_generators (simplex_faces l0) (&0)
     ==> frag_extend (\g. vertex_boundary (&0 + &1)
       (generator_vertices g))
           (frag_extend
              (\g. if MEM (HD l0) (generator_vertices g) then frag_0
                   else frag_of (Gmsm (Vertices
                          (CONS (HD l0) (generator_vertices g))))) x) =
         frag_sub x
           (frag_extend (\g. frag_of (Gmsm (Vertices [HD l0]))) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`x:generator frag`,`x:generator frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REWRITE_TAC[vertex_generators; FORALL_IN_GSPEC;
      GENERATOR_VERTICES] THEN
    REWRITE_TAC[INT_ADD_LID; INT_OF_NUM_EQ] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l0:int list`; `l:int list`] VCX_CONE_VERTEX) THEN
    ASM_REWRITE_TAC[INT_ADD_LID];
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC FRAG_MODULE]);;

(* the augmentation vanishes on boundaries *)
let VCX_AUGMENTATION_BOUNDARY = prove
 (`!(v:A) y. frag_extend (\g. frag_of v)
           (frag_extend (\g. vertex_boundary (&0 + &1)
             (generator_vertices g))
              y) = frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[vertex_boundary; INT_ADD_LID; INT_LT_REFL] THEN
  SUBGOAL_THEN `list_init (&1 + &1) (\i:int. i) = [&0;
    &1]` SUBST1_TAC THENL
   [REWRITE_TAC[list_init; INT_ARITH `~(&1 + &1:int < &0)`;
                INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; list_init_num; APPEND];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; VCX_SIGN_POWER_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_CMUL;
              FRAG_EXTEND_OF; FRAG_EXTEND_0] THEN
  SUBGOAL_THEN `sign_power (&1) = -- &1` SUBST1_TAC THENL
   [SIMP_TAC[SIGN_POWER; INT_POS; NUM_OF_INT_OF_NUM; INT_POW_1];
    CONV_TAC FRAG_MODULE]);;

(* a chain with support in {v} is a multiple of v *)
let VCX_FRAG_SING = prove
 (`!c (v:A). frag_support c SUBSET {v}
             ==> c = frag_cmul (dest_frag c v) (frag_of v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; DEST_FRAG_OF; FUN_EQ_THM] THEN
  X_GEN_TAC `w:A` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN
  REWRITE_TAC[INT_MUL_RZERO] THEN
  UNDISCH_TAC `frag_support (c:A frag) SUBSET {v}` THEN
  REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM; IN_SING] THEN
  ASM_MESON_TAC[]);;

(* Lemma "The simplicial homology of a simplex": trivial in degrees other
   than 0, and Z in degree 0, generated by the class of a vertex *)
let SIMPLEX_HOMOLOGY = prove
 (`!l0. vertex_list l0
        ==> (!n. ~(n = &0)
                 ==> trivial_group
                       (complex_homology (vertex_chains (simplex_faces
                         l0)) n)) /\
            group_isomorphism
              (integer_group,
               complex_homology (vertex_chains (simplex_faces l0)) (&0))
              (\a. right_coset (FST (vertex_chains
                (simplex_faces l0)) (&0))
                     (group_image
                        (FST (vertex_chains (simplex_faces l0)) (&1),
                         FST (vertex_chains (simplex_faces l0)) (&0))
                        (SND (vertex_chains (simplex_faces l0)) (&1)))
                     (frag_cmul a (frag_of (Gmsm (Vertices
                       [HD l0])))))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_complex (vertex_chains (simplex_faces l0))`
    MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_COMPLEX_VERTEX_CHAINS;
     VERTEX_COMPLEX_SIMPLEX_FACES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. FST (vertex_chains (simplex_faces l0)) n =
         free_abelian_group (vertex_generators (simplex_faces l0) n)) /\
    (!n. SND (vertex_chains (simplex_faces l0)) n =
         frag_extend (\g. vertex_boundary n (generator_vertices g)))`
  MP_TAC THENL [REWRITE_TAC[vertex_chains]; ALL_TAC] THEN
  SPEC_TAC(`vertex_chains (simplex_faces l0)`,
           `X:(int->(generator frag)group)#
              (int->generator frag->generator frag)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:int->(generator frag)group`;
                       `d:int->generator frag->generator frag`] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM])) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. group_carrier ((C:int->(generator frag)group) n) =
        {c | frag_support c SUBSET vertex_generators
          (simplex_faces l0) n} /\
        group_id (C n) = frag_0 /\ group_inv (C n) = frag_neg /\
        group_mul (C n) = frag_add`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> can (find_term ((=)
    `free_abelian_group:(generator->bool)->(generator frag)group`))
    (concl th))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`C:int->(generator frag)group`;
                   `d:int->generator frag->generator frag`; `n:int`]
      COMPLEX_HOMOLOGY_COSETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(C:int->(generator frag)group) n`;
      `group_kernel ((C:int->(generator frag)group) n,C (n - &1))
         ((d:int->generator frag->generator frag) n)`;
      `group_image ((C:int->(generator frag)group) (n + &1),C n)
         ((d:int->generator frag->generator frag) (n + &1))`]
      VCX_QUOTIENT_COSETS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[group_complex]; STRIP_TAC] THEN
    REWRITE_TAC[complex_homology; TRIVIAL_GROUP_ALT] THEN
    EXISTS_TAC `group_image ((C:int->(generator frag)group)
      (n + &1),C n)
                  ((d:int->generator frag->generator frag)
                    (n + &1))` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
    X_GEN_TAC `z:generator frag` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `z IN group_kernel ((C:int->(generator frag)group) n,
                   C (n - &1)) ((d:int->generator frag->generator
                     frag) n)` THEN
    ASM_REWRITE_TAC[group_kernel; group_image; IN_ELIM_THM; IN_IMAGE;
                    FREE_ABELIAN_GROUP] THEN
    STRIP_TAC THEN ASM_CASES_TAC `n < &0` THENL
     [SUBGOAL_THEN `vertex_generators (simplex_faces l0) n = {}`
       ASSUME_TAC THENL
       [REWRITE_TAC[vertex_generators; simplex_faces; EXTENSION;
         IN_ELIM_THM;
                    NOT_IN_EMPTY] THEN
        GEN_TAC THEN
          DISCH_THEN(X_CHOOSE_THEN `l:int list` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~(l:int list = [])` THEN
        REWRITE_TAC[GSYM LENGTH_EQ_NIL; GSYM INT_OF_NUM_EQ] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `z:generator frag = frag_0` SUBST1_TAC THENL
       [ASM_MESON_TAC[SUBSET_EMPTY; FRAG_SUPPORT_EQ_EMPTY];
         ALL_TAC] THEN
      EXISTS_TAC `frag_0:generator frag` THEN
      REWRITE_TAC[FRAG_EXTEND_0; FRAG_SUPPORT_0; EMPTY_SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC
     `frag_extend
        (\g. if MEM (HD l0) (generator_vertices g) then frag_0
             else frag_of (Gmsm (Vertices
                    (CONS (HD l0) (generator_vertices g))))) z` THEN
    ASM_SIMP_TAC[VCX_CONE_CHAINS] THEN
    MP_TAC(SPECL [`l0:int list`; `n:int`; `z:generator frag`]
      VCX_CONE_HOMOTOPY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_0;
                    FRAG_MODULE `frag_add x frag_0 = x:A frag`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C:int->(generator frag)group`;
                 `d:int->generator frag->generator frag`; `&0`]
    COMPLEX_HOMOLOGY_COSETS) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(C:int->(generator frag)group) (&0)`;
    `group_kernel ((C:int->(generator frag)group) (&0),C (&0 - &1))
       ((d:int->generator frag->generator frag) (&0))`;
    `group_image ((C:int->(generator frag)group) (&1),C (&0))
       ((d:int->generator frag->generator frag) (&1))`]
    VCX_QUOTIENT_COSETS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[group_complex];
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["car"; "id"; "mul"; "eq"; "eqB"; "choice"] (CONJUNCTS
        th)))] THEN
  SUBGOAL_THEN
   `!x. x IN group_kernel ((C:int->(generator frag)group) (&0),
     C (&0 - &1))
               ((d:int->generator frag->generator frag) (&0)) <=>
        frag_support x SUBSET vertex_generators (simplex_faces l0) (&0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `b ==> (a /\ b <=> a)`) THEN
    MATCH_MP_TAC FRAG_EXTEND_EQ_0 THEN REWRITE_TAC[vertex_boundary] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. frag_cmul a (frag_of (Gmsm (Vertices [HD l0]))) IN
        group_kernel ((C:int->(generator frag)group) (&0),C (&0 - &1))
          ((d:int->generator frag->generator frag) (&0))`
  (LABEL_TAC "vmem") THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (frag_of (Gmsm (Vertices [HD l0])))` THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF; SING_SUBSET] THEN
    REWRITE_TAC[vertex_generators; simplex_faces; IN_ELIM_THM] THEN
    EXISTS_TAC `[HD (l0:int list)]` THEN
      REWRITE_TAC[NOT_CONS_NIL; LENGTH] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [vertex_list]) THEN
    ASM_SIMP_TAC[SUBSEQUENCE_INCREASING; PAIRWISE; ALL] THEN
    UNDISCH_TAC `~(l0:int list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `l0:int list` list_CASES) THEN
    REWRITE_TAC[HD; MEM; NOT_CONS_NIL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[complex_homology; INT_ADD_LID] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
    INTEGER_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:int` THEN
     USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN CONV_TAC FRAG_MODULE;
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `c:generator frag->bool` THEN EQ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:generator frag` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `dest_frag (frag_extend (\g:generator. frag_of
      (Gmsm (Vertices
      [HD l0]))) x) (Gmsm (Vertices [HD l0]))` THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `frag_support x SUBSET vertex_generators (simplex_faces l0) (&0)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_div; group_image; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC
     `frag_extend
        (\g. if MEM (HD l0) (generator_vertices g) then frag_0
             else frag_of (Gmsm (Vertices
                    (CONS (HD l0) (generator_vertices g))))) x` THEN
    MP_TAC(SPECL [`l0:int list`; `&0`; `x:generator frag`]
      VCX_CONE_CHAINS) THEN
    MP_TAC(SPECL [`l0:int list`; `x:generator frag`]
      VCX_CONE_AUGMENTATION) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`frag_extend (\g:generator. frag_of (Gmsm (Vertices
      [HD l0]))) x`;
                   `Gmsm (Vertices [HD l0])`] VCX_FRAG_SING) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THEN
      EXISTS_TAC `(:generator)` THEN
      REWRITE_TAC[SUBSET_UNIV; FRAG_SUPPORT_OF; SUBSET_REFL];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [th])] THEN
    CONV_TAC FRAG_MODULE;
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[group_div; group_image; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:generator frag` (MP_TAC o
      AP_TERM `frag_extend (\g:generator. frag_of (Gmsm (Vertices
        [HD l0])))` o
      CONJUNCT1)) THEN
    REWRITE_TAC[REWRITE_RULE[INT_ADD_LID]
      VCX_AUGMENTATION_BOUNDARY] THEN
    REWRITE_TAC[FRAG_EXTEND_ADD; FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL;
                FRAG_EXTEND_OF] THEN
    DISCH_THEN(MP_TAC o C AP_THM `Gmsm (Vertices [HD l0])` o
      AP_TERM `dest_frag:generator frag->generator->int`) THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL;
      DEST_FRAG_OF;
                DEST_FRAG_0] THEN
    INT_ARITH_TAC]);;
