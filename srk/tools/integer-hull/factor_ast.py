"""Incremental Boolean evaluation of an ISL predicate over named integer parameters."""
from functools import lru_cache

def compile_factor(parameters, expr, api):
    read, copy, meet, union, complement, coalesce, num, check = api
    prefix = '[' + ','.join(sorted(parameters)) + '] -> { [] : '
    def literal(s):
        return check(read((prefix + s + ' }').encode()))
    @lru_cache(maxsize=4096)
    def evaluate(s):
        s = s.strip()
        if s[:1] != '(' or s[-1:] != ')':
            return literal(s)
        body = s[1:-1]
        depth, start, join = 0, 0, None
        operands = []
        i=0
        while i<len(body):
            if body[i]=='(': depth+=1
            elif body[i]==')':
                depth-=1
                if depth<0:return literal(s)
            elif not depth and body[i]==' ':
                op = next((x for x in (' and ',' or ') if body.startswith(x,i)), None)
                if op:
                    if join and op!=join:return literal(s)
                    join=op; operands.append(body[start:i])
                    i+=len(op);start=i;continue
            i+=1
        if depth:return literal(s)
        if join:
            operands.append(body[start:])
            vals=[evaluate(o) for o in dict.fromkeys(operands)]
            vals.sort(key=num)
            result=copy(vals[0])
            op = meet if join==' and ' else union
            for arg in vals[1:]:
                result=check(coalesce(check(op(result,copy(arg)))))
            return result
        if body.startswith('not '):
            return check(coalesce(check(complement(copy(evaluate(body[4:]))))))
        return literal(s)
    return copy(evaluate(expr))
