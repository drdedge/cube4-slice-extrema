"""Regenerate phase.tex with Python 3. The proof uses exact comparisons."""
from pathlib import Path
from math import sqrt

lo, tau, end = .258, .258185226220714, 1/sqrt(13)


def ustar(t):
    left, right = .5, .63
    for _ in range(55):
        u = (left+right)/2
        z = 1-t*sqrt(3+u*u)
        q = 3*(1+u)*z**3+3*u*u*z*z-9*u*u*(1-u)*z+u**3*(u-2)
        if q > 0:
            left = u
        else:
            right = u
    return (left+right)/2


def panel(wide):
    a, b = (tau, end) if wide else (lo, .2584)
    lower, upper = (.49, .65) if wide else (.56, 1.05)

    def xy(t,u):
        return f'({6.0*(t-a)/(b-a):.5f},{2.95*(u-lower)/(upper-lower):.5f})'

    yield r'\begin{scope}[xshift=' + ('7.7' if wide else '0') + 'cm]'
    yield r'\draw[black!65] (0,3.1) node[above] {$u$} -- (0,0) -- (6.05,0) node[right] {$t$};'
    for y in ([.5,.55,.6] if wide else [.6,.8,1]):
        yield r'\draw[black!15] '+xy(a,y)+' -- '+xy(b,y)+';'
        yield r'\node[left] at '+xy(a,y)+' {$'+str(y)+'$};'
    ticks = [(tau,r'\tau'),(.27,'0.27'),(end,'t_b')] if wide else [(lo,'0.258'),(tau,r'\tau'),(b,'0.2584')]
    for t, label in ticks:
        yield r'\draw '+xy(t,lower)+r' -- ++(0,-.07) node[below] {$'+label+'$};'
    if not wide:
        yield r'\draw[blue!65!black,thick] '+xy(a,1)+' -- '+xy(tau,1)+';'
        yield r'\draw[densely dashed,black!45] '+xy(tau,lower)+' -- '+xy(tau,1)+';'
        yield r'\fill[blue!65!black] '+xy(tau,1)+' circle (1.65pt);'
        yield r'\node[right] at '+xy(tau,1)+r' {diagonal};'
    yield r'\draw[teal!80!black,thick] plot coordinates {'
    for i in range(61):
        t=tau+(b-tau)*i/60
        yield xy(t,ustar(t))
    yield '};'
    yield r'\fill[teal!80!black] '+xy(tau,ustar(tau))+' circle (1.65pt);'
    if wide:
        yield r'\fill[teal!80!black] '+xy(end,.5)+' circle (1.65pt);'
        yield r'\node[above right] at '+xy(.27,ustar(.27))+r' {$u_t$};'
    yield r'\end{scope}'


if __name__=='__main__':
    assert abs(ustar(.27)-.535677537495665)<1e-12
    data=[r'\begin{tikzpicture}[font=\footnotesize]',*panel(False),*panel(True),r'\end{tikzpicture}']
    Path(__file__).with_name('phase.tex').write_bytes(('\n'.join(data)+'\n').encode())
