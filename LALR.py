import copy
from collections import defaultdict
import sys
import traceback


sys.setrecursionlimit(2000)

class Grammar:
    
    def __init__(self, rules, start_symbol):
        
        self.original_rules = copy.deepcopy(rules)
        self.start = start_symbol
        self.terminals = set()      
        self.non_terminals = set()  
        
       
        for head, body in rules:
            self.non_terminals.add(head)  
            for char in body:
                
                if not char.isupper() and char not in self.non_terminals: 
                    self.terminals.add(char)  
        self.terminals.add('$')  
        self.terminals.discard('e')  

        
        self.rules = []
        
        
        self.start_aug = start_symbol + "'"  
        self.rules.append((self.start_aug, [start_symbol]))  
        self.non_terminals.add(self.start_aug)  

        
        for r in self.original_rules:
            head, body = r
            if list(body) == ['e'] or list(body) == ['@']:
                self.rules.append((head, ['']))
            else:
                self.rules.append((head, list(body)))
                  
            
        
        self._first_sets = {}
        self._calculate_first_sets()

    def _calculate_first_sets(self):
       
        changed = True
        for t in self.terminals - {'$'}:
            self._first_sets[t] = {t}  
        for nt in self.non_terminals:
            self._first_sets[nt] = set()  
        self._first_sets['e'] = {'e'}  

       
        while changed:
            changed = False
            for head, body in self.rules:
                initial_size = len(self._first_sets[head])
                current_first_set = self.get_first(body)  
                self._first_sets[head].update(current_first_set)  
                if len(self._first_sets[head]) > initial_size:
                    changed = True  

    def get_first(self, sequence):
        if not sequence: return {'e'}  
        if isinstance(sequence, str):
            sequence = [sequence]  
        first_set = set()
        found_epsilon = True
        
        for sym in sequence:
            f = self._first_sets.get(sym, set())  
            if not f and sym in self.terminals:
                f = {sym}  
            first_set.update(f - {'e'})  
            
            if 'e' not in f:
                found_epsilon = False  
                break
                
        if found_epsilon and 'e' in self._first_sets.get(sequence[-1], set()):
            first_set.add('e')  
        return first_set


class Item:
    def __init__(self, lhs, rhs, dot, lookahead):
        self.lhs = lhs  
        self.rhs = tuple(rhs)   
        self.dot = dot  
        self.lookahead = tuple(sorted(list(set(lookahead))))  
        
       
        if self.rhs == ('e',):
            self.dot = 1 if self.dot > 0 else 0  

    def core(self):
        
        return (self.lhs, self.rhs, self.dot)

    def __repr__(self):
        rhs_list = list(self.rhs)
        if not rhs_list:
            rhs_str = "."
        else:
            rhs_str = "".join(rhs_list[:self.dot]) + "." + "".join(rhs_list[self.dot:])

        lookahead_str = "/".join(self.lookahead)
        return f"[{self.lhs}->{rhs_str}, {lookahead_str}]"

    def __eq__(self, other):
        
        return self.core() == other.core() and self.lookahead == other.lookahead

    def __hash__(self):
        
        return hash((self.lhs, self.rhs, self.dot, self.lookahead))

def closure(items, grammar):
    current_items_map = {}
    for item in items:
        key = item.core()
        current_items_map[key] = item  
        
    queue = list(current_items_map.values())
    
    while queue:
        item = queue.pop(0)
        
        if item.rhs == ('e',) and item.dot == 0:
            continue
            
        if item.dot < len(item.rhs):
            symbol_after_dot = item.rhs[item.dot]  
            
            if symbol_after_dot in grammar.non_terminals:
                beta = item.rhs[item.dot+1:]  
                new_lookaheads_set = set()
                first_beta = grammar.get_first(beta)  
                
                new_lookaheads_set.update(first_beta - {'e'})  
                if 'e' in first_beta:
                    new_lookaheads_set.update(item.lookahead)  
                    
                new_lookaheads_tuple = tuple(sorted(list(new_lookaheads_set)))
                
               
                for head, body in grammar.rules:
                    if head == symbol_after_dot:
                        core_sig = (head, tuple(body), 0)
                        existing_item = current_items_map.get(core_sig)
                        
                        if existing_item:
                            
                            merged_la = tuple(sorted(list(set(existing_item.lookahead + new_lookaheads_tuple))))
                            if merged_la != existing_item.lookahead:
                                new_merged_item = Item(head, body, 0, list(merged_la))
                                current_items_map[core_sig] = new_merged_item
                                queue.append(new_merged_item)
                        else:
                            
                            new_item = Item(head, body, 0, list(new_lookaheads_tuple))
                            current_items_map[core_sig] = new_item
                            queue.append(new_item)
                            
    return sorted(list(current_items_map.values()), key=lambda x: (x.lhs, x.rhs, x.dot, x.lookahead))


def goto(items, symbol, grammar):
    
    moved_items = []
    
    
    for item in items:
        if item.dot < len(item.rhs) and item.rhs[item.dot] == symbol:
            moved_items.append(Item(item.lhs, item.rhs, item.dot + 1, item.lookahead))
    
    if not moved_items:
        return []  
        
    return closure(moved_items, grammar) 

def generate_clr_states(grammar):
    start_prod = grammar.rules[0]  
    start_item = Item(start_prod[0], start_prod[1], 0, ['$'])  
    I0 = closure([start_item], grammar)  
    states = [I0]  
    transitions = {}  
    queue = [0]  
    
    def get_state_signature(state):
        
        return frozenset(state) 
        
    state_signatures = {get_state_signature(I0): 0}  
    
    while queue:
        current_idx = queue.pop(0)  
        current_state = states[current_idx]
        symbols_to_shift = set()
        
        
        for item in current_state:
            if item.dot < len(item.rhs) and item.rhs[item.dot] != 'e':
                symbols_to_shift.add(item.rhs[item.dot])
                
       
        for sym in symbols_to_shift:
            next_state = goto(current_state, sym, grammar)
            if not next_state: continue  
                
            next_sig = get_state_signature(next_state)
            state_exists = state_signatures.get(next_sig, -1)
            
            if state_exists != -1:
                transitions[(current_idx, sym)] = state_exists
            else:
                states.append(next_state)
                new_state_idx = len(states) - 1
                state_signatures[next_sig] = new_state_idx
                transitions[(current_idx, sym)] = new_state_idx
                queue.append(new_state_idx)
                
    return states, transitions

def get_lalr_table(grammar):   
    print("--- Building LALR(1) Table ---")
    clr_states, clr_transitions = generate_clr_states(grammar) 
    print(f"Generated {len(clr_states)} CLR(1) states.") 
    
   
    core_groups = defaultdict(list)
    for idx, state in enumerate(clr_states):
        core_sig = frozenset([item.core() for item in state])  
        core_groups[core_sig].append(idx)  
    
    lalr_map = {}  
    lalr_states = [] 
    new_idx = 0
    
    
    for core_sig, indices in core_groups.items():
        merged_items_cores = defaultdict(set)
        
        
        for old_idx in indices:
            for item in clr_states[old_idx]:
                merged_items_cores[item.core()].update(item.lookahead)
                
     
        merged_state = []
        for core_val, lookaheads in merged_items_cores.items():
            lhs, rhs, dot = core_val
            merged_state.append(Item(lhs, rhs, dot, list(lookaheads)))  
            
        merged_state = sorted(merged_state, key=lambda x: (x.lhs, x.rhs, x.dot, x.lookahead))
        lalr_states.append(merged_state)
        
       
        for old_idx in indices:
            lalr_map[old_idx] = new_idx
        new_idx += 1
        
    print(f"Shrunk to {len(lalr_states)} LALR(1) states.")
    
    action = {}  
    goto_table = {}  
    
    
    precedence = {
        '+': (1, 'left'),   
        '*': (2, 'left'),   
        'id': (0, None),    
        '(': (0, None),     
        ')': (0, None),     
        '$': (0, None),     
    }

   
    for (old_from, sym), old_to in clr_transitions.items():
        new_from = lalr_map[old_from]  
        new_to = lalr_map[old_to]
        
        if sym in grammar.terminals:
            key = (new_from, sym)  
            action[key] = f"s{new_to}"  
        elif sym in grammar.non_terminals:
            goto_table[(new_from, sym)] = new_to  

    is_lalr = True  
    
    reduction_candidates = defaultdict(list)
    
    for idx, state in enumerate(lalr_states):
        for item in state:
           
            is_reduction = (item.dot == len(item.rhs)) or (item.rhs == ('e',) and item.dot == 1)
            
            if is_reduction:
                
                prod_idx = -1
                for p_i, (h, b) in enumerate(grammar.rules):
                    if h == item.lhs and tuple(b) == item.rhs: 
                        prod_idx = p_i
                        break
                        
                if prod_idx == -1: continue  
                
                if item.lhs == grammar.start_aug:
                    if '$' in item.lookahead:
                         
                        if action.get((idx, '$')) not in (None, 'ACC'):
                            print(f"** Conflict: ACC conflict in state {idx}")
                            is_lalr = False
                        action[(idx, '$')] = "ACC"  
                    continue
                
                new_action = f"r{prod_idx}"  
                
                
                for la in item.lookahead:
                    reduction_candidates[(idx, la)].append({
                        'action': new_action, 
                        'rhs': item.rhs, 
                        'prod_idx': prod_idx
                    })

    
    all_keys = set(action.keys()) | set(reduction_candidates.keys())
    
    for key in sorted(list(all_keys)):
        idx, la = key  
        existing_shift = action.get(key) if action.get(key, "").startswith('s') else None
        reductions = reduction_candidates.get(key, [])
        
        
        if len(reductions) > 1:
            print(f"** Conflict: Reduce-Reduce in state {idx} on '{la}'. Actions: {[r['action'] for r in reductions]}")
            is_lalr = False
            continue        
            
        
        if existing_shift and reductions:
            new_reduction = reductions[0]['action']  
            prod_idx_r = reductions[0]['prod_idx']   
            rhs_list_r = reductions[0]['rhs']        
            
            
            prod_token = None
            for sym in reversed(rhs_list_r):  
                if sym in grammar.terminals:
                    prod_token = sym  
                    break
            
            
            prod_prec, prod_assoc = precedence.get(prod_token, (0, 'left'))  
            shift_prec, shift_assoc = precedence.get(la, (0, None))        
            
            
            
            if prod_prec < shift_prec: 
                
                action[key] = existing_shift 
            elif prod_prec > shift_prec: 
                
                action[key] = new_reduction
            else: 
                
                if prod_assoc == 'left': 
                    
                    action[key] = new_reduction
                elif prod_assoc == 'right': 
                    
                    action[key] = existing_shift
                else:
              
                    print(f"** Conflict: Shift-Reduce in state {idx} on '{la}'. Existing shift: {existing_shift}, New reduction: {new_reduction} (Unresolved)") 
                    is_lalr = False
                    
        elif reductions and not existing_shift:
            action[key] = reductions[0]['action']  
            
        
        elif existing_shift and not reductions:
            pass

    if not is_lalr:
        print("\n--- The grammar is **NOT LALR(1)** due to unresolvable conflicts. ---")
    else:
        print("\n--- The grammar is **LALR(1) after applying precedence rules**. ---")
        
    return action, goto_table


def print_first_follow(grammar):
    print("\n--- FIRST Sets ---")
    non_terminals_to_print = sorted(list(grammar.non_terminals - {grammar.start_aug}))
    for nt in non_terminals_to_print:
        print(f"{nt}: {sorted(list(grammar._first_sets.get(nt, set())))}") 
        
    print("\n--- Pseudo-FOLLOW Sets (Approximation from CLR(1) Lookahead) ---")
    try:
        clr_states, _ = generate_clr_states(grammar) 
    except Exception as e:
        print(f"Error generating CLR states for FOLLOW approximation: {e}")
        return
        
    follow_approx = defaultdict(set)
    for state in clr_states:
        for item in state:
            is_reduction = (item.dot == len(item.rhs)) or (item.rhs == ('e',) and item.dot == 1)
            if is_reduction and item.lhs != grammar.start_aug:
                follow_approx[item.lhs].update(item.lookahead)  
                
    for nt in non_terminals_to_print:
        print(f"{nt}: {sorted(list(follow_approx[nt]))}")
    print("--------------------------------------")

def print_canonical_collection(grammar):
    print("\n--- Canonical Collection (CLR(1) Items) ---")
    try:
        clr_states, _ = generate_clr_states(grammar)
    except Exception as e:
        print(f"Error generating CLR states: {e}")
        return
        
    states_to_print = min(12, len(clr_states)) 
    for i in range(states_to_print):
        print(f"State {i} :")
        for item in clr_states[i]:
            print(f"  {item}")  
        print("-" * 20)
        
    if len(clr_states) > states_to_print:
        print(f"... and {len(clr_states) - states_to_print} more states.")
    print("--------------------")

def print_table(action, goto_tbl, terminals, non_terminals, num_states, grammar):
    print("\n--- LALR Parsing Table (Action/Goto) ---")
      
    terminals_order = sorted(list(terminals - {'$'}) + ['$'])
    
    non_terminals_order = sorted(list(non_terminals - {grammar.start_aug})) 
    
    action_headers = [t for t in terminals_order if t in terminals]
    goto_headers = [nt for nt in non_terminals_order if nt in non_terminals and nt != grammar.start_aug]
    
    col_width = 7  
    num_cols = len(action_headers) + len(goto_headers)
    sep_line_len = 8 + (col_width + 3) * num_cols 
    sep_line = "-" * sep_line_len
    
    action_label = " | ".join([f"{'ACTION':^{col_width}}"] * len(action_headers))
    goto_label = " | ".join([f"{'GOTO':^{col_width}}"] * len(goto_headers))
    header_line1 = f"{'State':<6} | " + action_label + " | " + goto_label + " |"
    print(header_line1)
    
    header_line2 = f"{'':<6} | " + " | ".join([f"{h:<{col_width}}" for h in action_headers]) + " | " + " | ".join([f"{h:<{col_width}}" for h in goto_headers]) + " |"
    print(header_line2)
    print(sep_line)
    
    for i in range(num_states):
        row = f"{i:<6} | "  
        
        for h in action_headers:
            val = action.get((i, h), "-")       
            row += f"{val:<{col_width}} | "
            
        for h in goto_headers:
            val = str(goto_tbl.get((i, h), "-"))  
            row += f"{val:<{col_width}} | "
            
        print(row)
        
    print(sep_line)

def print_production_rules(grammar):
    print("\n--- Production Rules (R0, R1, ...) ---")
    for i, (lhs, rhs) in enumerate(grammar.rules):
        rhs_str = "".join(rhs) if rhs != ['e'] else 'e'   
        print(f"R{i}: {lhs} -> {rhs_str}")
    print("--------------------------------------")

def parse_string(action, goto_tbl, string, grammar):
    if not string:
        print("\n--- No input string to test ---")
        return
        
    print("\n--- LALR Parsing Trace (Stack, Input, Action) ---")
    print(f"Input String: **{string}**")
    
    stack = [0]  
    ptr = 0  
    inp = string + "$" 
    
    print(f"{'Stack':<25} | {'Input':<15} | {'Action':<15}")
    print("-" * 55)
    
    while True:
        state = stack[-1]  
        
        char = None
        next_ptr = ptr
        if ptr >= len(inp):
            char = '$'
        else:
            
            if inp[ptr:].startswith('id'):
                char = 'id'
                next_ptr = ptr + 2
            else:
                char = inp[ptr]
                next_ptr = ptr + 1
            
        act = action.get((state, char))       
        
        stack_str = " ".join(map(str, stack))
        input_str = inp[ptr:]
        if act != "ACC":
            print(f"{stack_str:<25} | {input_str:<15} | {act if act else 'Error'}")
            
        if act is None:
            print("\nResult: **Rejected** (Syntax Error: No action defined)")
            return
            
        if act == "ACC":
            print(f"{stack_str:<25} | {input_str:<15} | {act}")
            print("\nResult: **Accepted**")
            return
            
        if act.startswith("s"):
            new_state = int(act[1:])
            stack.append(char)  
            stack.append(new_state)  
            ptr = next_ptr  
            
        elif act.startswith("r"):
            prod_idx = int(act[1:])   
            lhs, rhs_list = grammar.rules[prod_idx]  
            
            pop_count = len(rhs_list)
            if len(rhs_list) == 1 and rhs_list[0] == 'e':
                pop_count = 0   
                
            for _ in range(pop_count * 2): 
                stack.pop() 
                
            top = stack[-1]  
            new_state = goto_tbl.get((top, lhs))        
            
            stack.append(lhs)  
            stack.append(new_state)     
            
            if new_state is None:
                print(f"\nResult: **Rejected** (Syntax Error: GOTO not defined after reduction R{prod_idx} by {lhs})")
                return



def get_custom_grammar():
    print("\n--- Enter Custom Grammar ---")
    start_symbol = input("Enter the start symbol (e.g., E or S): ").strip().upper()
    if not start_symbol:
        print("Error: Start symbol must be entered.")
        return None, None, None
    
    print("\nEnter grammar rules (Example: E -> E+T | T; Use '@' for epsilon).") 
    print("NOTE: Tokens can be single characters or 'id'. Use no spaces on RHS.")
    print("Type 'done' when finished.")
    
    custom_rules = []
    while True:
        rule_input = input(f"Rule (e.g., A -> xYz | P), or 'done': ")
        if rule_input.lower() == 'done':
            break
            
        try:
            if '->' not in rule_input:
                print("Incorrect input format. Must contain '->'.")
                continue
            
            head, body_str = rule_input.split('->')  
            head = head.strip().upper()      
            alternatives = body_str.split('|')  
            
            for alt in alternatives:
                alt = alt.strip()
                if not alt: 
                    continue
                
                if alt == '@':
                    body_symbols = []     
                else:
                       
                    temp_token = 'ID_TOKEN_REPLACEMENT'
                    processed_alt = alt.replace('id', temp_token)  
                    body_symbols = []
                    i = 0
                    
                        
                    while i < len(processed_alt):
                        if processed_alt[i:i+len(temp_token)] == temp_token:
                            body_symbols.append('id')  
                            i += len(temp_token)
                        else:
                            body_symbols.append(processed_alt[i])  
                            i += 1
                    
                if head and body_symbols is not None:
                    custom_rules.append((head, body_symbols))    
                    
        except Exception as e:
            print(f"Incorrect input format or parsing error: {e}. Please review.")
            
    if not custom_rules:
        print("No rules were entered.")
        return None, None, None
    
    
    custom_string = input("Enter the input string to test (e.g., id+id, leave empty to skip): ").strip()
    return custom_rules, start_symbol, custom_string


def run_test_case(rules, start_symbol, input_string=None):
    try:
       
        grammar = Grammar(rules, start_symbol)    
        print_production_rules(grammar)    
        print("")
        print_canonical_collection(grammar)  
        print_first_follow(grammar)     
        act, goto = get_lalr_table(grammar)  
        
        if act and goto:
            all_indices = list(act.keys()) + list(goto.keys())
            states_count = max(i for i, sym in all_indices) + 1 if all_indices else 0
            
            print_table(act, goto, grammar.terminals, grammar.non_terminals, states_count, grammar)    
            
            if input_string:
                \
                parse_string(act, goto, input_string, grammar)     
                
            return True
        return False
        
    except Exception as e:
        print(f"\n** An error occurred while running the case: {e} **")
        traceback.print_exc()  
        return False

def main_menu():
     
    
     
    test_cases = {
        1: {
            'name': "S -> CC, C -> cC | d", 
            'rules': [
            ('S', ['C', 'C']),
            ('C', ['c', 'C']),
            ('C', ['d'])
    ], 
            'start': 'S', 
            'input': "cdd"
        },
        2: {
            'name': "S->E, E->E+T|T, T->T*F|F, F->(E)|id", 
            'rules': [
        ('S', ['E']),  
        ('E', ['E', '+', 'T']),  
        ('E', ['T']),  
        ('T', ['T', '*', 'F']),  
        ('T', ['F']),  
        ('F', ['(', 'E', ')']),  
        ('F', ['id'])  
    ], 
            'start': 'S', 
            'input': "id+id*id"
        },
    }
    
    while True:
        print("\n" + "="*50)
        print("       Interactive LALR(1) Parser Tester")
        print("="*50)
        print("1. Run Example 1: (S -> CC, C -> cC | d)")
        print("2. Run Example 2: (S->E, E->E+T|T, F->(E)|id)")
        print("3. Enter Custom Grammar and Test")
        print("4. Exit")
        
        choice = input("Select option number (1-4): ")
        
        if choice in ['1', '2']:
            case_id = int(choice)
            case = test_cases[case_id]
            rules_copy = copy.deepcopy(case['rules'])  
            print(f"\n<<< Running Case: {case['name']} >>>")
            run_test_case(rules_copy, case['start'], case['input'])   
            
        elif choice == '3':
            rules, start, input_str = get_custom_grammar() 
            if rules and start:
                print("\n<<< Running Custom Grammar >>>")
                run_test_case(rules, start, input_str)  
                
        elif choice == '4':
            print("Exiting program. Goodbye.")
            break
            
        else:
            print("Invalid option. Please choose from 1 to 4.")

if __name__ == "__main__":
    main_menu() 